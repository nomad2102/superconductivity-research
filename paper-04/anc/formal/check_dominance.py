"""Audit Dominance.lean against the existing, digest-checked Gap dependency."""
import hashlib
import os
import re
import subprocess
import sys

from check_enclosure import ALLOWED, CACHE, ROOT, memory_check

TARGETS = ("lower", "positive", "transfer", "energy_lower", "energy_positive", "exclude")


def run():
    dependency = (ROOT / "Gap.lean").read_bytes()
    gap = hashlib.sha256(dependency).hexdigest()
    if gap not in (ROOT / "gap-axioms.txt").read_text(encoding="utf8"):
        raise SystemExit("Gap.lean differs from its recorded audit")
    if not (CACHE / "Gap.olean").exists() or not (CACHE / "Gap.digest").exists() or \
            (CACHE / "Gap.digest").read_text() != gap:
        raise SystemExit("Rebuild the base module first using python -B check_enclosure.py --base")
    source = (ROOT / "Dominance.lean").read_bytes()
    if re.search(rb"\b(axiom|sorry|admit|native_decide|unsafe|opaque)\b", source):
        raise SystemExit("Forbidden proof shortcut")
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    local = ROOT / "lean-4.12.0-windows" / "bin" / "lean.exe"
    memory_check()
    if os.name == "nt" and local.is_file():
        lean = str(local)
        library = ROOT / "mathlib" / ".lake"
        imports = [library / "build" / "lib"]
        imports += [p / ".lake" / "build" / "lib" for p in sorted((library / "packages").iterdir())]
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in imports if p.is_dir())
    else:
        lean = "lean"
        env["LEAN_PATH"] = subprocess.check_output(
            ["lake", "env", sys.executable, "-c", 'import os;print(os.environ["LEAN_PATH"])'],
            cwd=ROOT, env=env, text=True).strip()
    env["LEAN_PATH"] = str(CACHE) + os.pathsep + env["LEAN_PATH"]
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, env=env, text=True).strip()
    if "4.12.0" not in version:
        raise SystemExit(version)
    memory_check()
    print("Checking Dominance.lean", flush=True)
    proc = subprocess.run([lean, "-j", "1", "Dominance.lean"], cwd=ROOT, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          errors="replace", encoding="utf8")
    output = proc.stdout
    print(output, end="", flush=True)
    if proc.returncode or re.search(r"error:|warning:|sorryAx", output):
        raise SystemExit("Lean did not finish cleanly")
    for name in TARGETS:
        key = "'Gap.Dominance." + name + "' depends on axioms: "
        found = re.search(re.escape(key) + r"\[([^]]*)\]", output)
        if not found or not set(found.group(1).split(", ")) <= ALLOWED:
            raise SystemExit("Missing or unexpected axiom report for " + name)
    if source != (ROOT / "Dominance.lean").read_bytes() or dependency != (ROOT / "Gap.lean").read_bytes():
        raise SystemExit("A source changed during the check")
    digest = hashlib.sha256(source).hexdigest()
    report = f"{version}\nGap.lean SHA256 {gap}\nDominance.lean SHA256 {digest}\n{output}"
    (ROOT / "dominance-axioms.txt").write_text(report, encoding="utf8", newline="\n")


if __name__ == "__main__":
    run()
