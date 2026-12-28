"""Build the audited dependency and verify Enclosure.lean with one Lean process at a time."""
from pathlib import Path
import ctypes
import hashlib
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
CACHE = ROOT / ".lake" / "gap-proof"
TARGETS = ("tighten", "ordinary_valid", "two_step", "refined_valid", "after_steps", "exclude")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def memory_check():
    if os.name != "nt":
        return
    fields = (ctypes.c_uint64 * 8)()
    fields[0] = ctypes.sizeof(fields)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(fields)):
        raise OSError("Memory check failed")
    free = fields[2] // (1024*1024)
    print(f"Available memory before build: {free} MiB", flush=True)
    if free < 400:
        raise SystemExit("Insufficient memory to start a check")


def run():
    CACHE.mkdir(parents=True, exist_ok=True)
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    local = ROOT / "lean-4.12.0-windows" / "bin" / "lean.exe"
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
    memory_check()
    version = subprocess.check_output([lean, "--version"], cwd=ROOT, env=env, text=True).strip()
    if "4.12.0" not in version:
        raise SystemExit(version)

    def check(file, *options):
        memory_check()
        print("Checking", file, flush=True)
        proc = subprocess.run([lean, "-j", "1", *options, file], cwd=ROOT, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              errors="replace", encoding="utf8")
        print(proc.stdout, end="", flush=True)
        if proc.returncode or re.search(r"error:|warning:|sorryAx", proc.stdout):
            raise SystemExit("Lean did not finish cleanly")
        return proc.stdout

    gap = hashlib.sha256((ROOT / "Gap.lean").read_bytes()).hexdigest()
    if gap not in (ROOT / "gap-axioms.txt").read_text(encoding="utf8"):
        raise SystemExit("The underlying Gap.lean source differs from its audit")
    obj = CACHE / "Gap.olean"
    stamp = CACHE / "Gap.digest"
    if "--reuse" not in sys.argv or not obj.exists() or not stamp.exists() or stamp.read_text() != gap:
        check("Gap.lean", "-o", str(obj))
        stamp.write_text(gap)
    if "--base" in sys.argv:
        return
    source = (ROOT / "Enclosure.lean").read_bytes()
    if re.search(rb"\b(axiom|sorry|admit|native_decide|unsafe|opaque)\b", source):
        raise SystemExit("Forbidden proof shortcut")
    output = check("Enclosure.lean")
    for name in TARGETS:
        key = "'Gap.Bounds." + name + "' depends on axioms: "
        found = re.search(re.escape(key) + r"\[([^]]*)\]", output)
        if not found or not set(found.group(1).split(", ")) <= ALLOWED:
            raise SystemExit("Missing or unexpected axiom report for " + name)
    if source != (ROOT / "Enclosure.lean").read_bytes():
        raise SystemExit("Enclosure source changed during the check")
    if gap != hashlib.sha256((ROOT / "Gap.lean").read_bytes()).hexdigest():
        raise SystemExit("Base source changed during the check")
    digest = hashlib.sha256(source).hexdigest()
    report = f"{version}\nGap.lean SHA256 {gap}\nEnclosure.lean SHA256 {digest}\n{output}"
    (ROOT / "enclosure-axioms.txt").write_text(report, encoding="utf8", newline="\n")


if __name__ == "__main__":
    run()
