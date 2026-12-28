"""Recheck Gap.lean directly and save the theorem audit only on a clean build."""
from pathlib import Path
import hashlib
import os
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parent
TARGETS = ("directed_edge", "row_remainder", "signed_inequality", "signed_exclusion",
           "positive_part", "Solution.signed", "Solution.positive", "Solution.signed_from_rows")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run():
    env = {**os.environ, "LEAN_NUM_THREADS": "1"}
    local = ROOT / "lean-4.12.0-windows" / "bin" / "lean.exe"
    if local.is_file() and os.name == "nt":
        command = [str(local)]
        library = ROOT / "mathlib" / ".lake"
        imports = [library / "build" / "lib"]
        imports += [p / ".lake" / "build" / "lib" for p in sorted((library / "packages").iterdir())]
        env["LEAN_PATH"] = os.pathsep.join(str(p) for p in imports if p.is_dir())
    else:
        if not shutil.which("lake"):
            raise SystemExit("Set up Lake and the local Mathlib project first.")
        command = ["lake", "env", "lean"]
    source = (ROOT / "Gap.lean").read_bytes()
    if re.search(rb"\b(axiom|sorry|admit|native_decide|unsafe|opaque)\b", source):
        raise SystemExit("Forbidden proof shortcut")
    version = subprocess.check_output(command + ["--version"], cwd=ROOT, env=env, text=True).strip()
    if "4.12.0" not in version:
        raise SystemExit(version)
    print(version, flush=True)
    process = subprocess.run(command + ["-j", "1", "Gap.lean"], cwd=ROOT, env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                             encoding="utf8", errors="replace")
    print(process.stdout, end="", flush=True)
    if process.returncode or re.search(r"error:|warning:|sorryAx", process.stdout):
        raise SystemExit("Lean did not finish cleanly")
    for name in TARGETS:
        key = "'Gap." + name + "' depends on axioms: "
        found = re.search(re.escape(key) + r"\[([^]]*)\]", process.stdout)
        if not found or not set(found.group(1).split(", ")) <= ALLOWED:
            raise SystemExit("Missing or unexpected axiom report for " + name)
    if source != (ROOT / "Gap.lean").read_bytes():
        raise SystemExit("The source changed while checking")
    digest = hashlib.sha256(source).hexdigest()
    report = f"{version}\nGap.lean SHA256 {digest}\n{process.stdout}"
    (ROOT / "gap-axioms.txt").write_text(report, encoding="utf8", newline="\n")


if __name__ == "__main__":
    run()
