"""Rebuild both modules and check every stated theorem's dependencies."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MODULES = {"PaperFive": "audit.json", "Revision": "audit-revision.json"}
ALLOWED = {"Classical.choice", "propext", "Quot.sound"}


def run(command, env):
    result = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if result.returncode:
        sys.stderr.buffer.write(result.stdout.encode("utf-8"))
        raise RuntimeError(f"Command failed ({result.returncode})")
    return result.stdout.strip()


def verify(lean, mathlib, module):
    source = ROOT / f"{module}.lean"
    env = dict(os.environ, LEAN_NUM_THREADS="1", PYTHONUTF8="1")
    if mathlib:
        lake = mathlib.resolve() / ".lake"
        roots = [lake, *(p / ".lake" for p in sorted((lake / "packages").iterdir()))]
        search = [str(p / "build/lib") for p in roots if (p / "build/lib").is_dir()]
    else:
        paths = run(["lake", "env", sys.executable, "-c",
                     "import os; print(os.environ['LEAN_PATH'])"], env)
        search = [str((ROOT / p).resolve()) for p in paths.split(os.pathsep) if p]
    exe = str(lean.resolve()) if lean else shutil.which("lean")
    if not exe:
        raise RuntimeError("Lean is required. Supply --lean or use the pinned toolchain.")
    version = run([exe, "--version"], env)
    if "version 4.12.0," not in version:
        raise RuntimeError(f"Expected Lean 4.12.0, found {version}")
    print(version, flush=True)

    code = source.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx|"
                 r"ofReduceBool|extern|run_tac|run_cmd)\b", code):
        raise ValueError(f"Review proof shortcuts in {source.name}")
    names = re.findall(r"^(?:theorem|lemma) (\w+)", code, re.M)
    queries = re.findall(r"^#print axioms (\S+)", code, re.M)
    if not names or sorted(names) != sorted(q.rsplit(".", 1)[-1] for q in queries):
        raise ValueError("Add one dependency query for every theorem and lemma")
    with tempfile.TemporaryDirectory(prefix="two-band-") as tmp:
        target = Path(tmp) / f"{module}.olean"
        env["LEAN_PATH"] = os.pathsep.join([tmp, *search])
        log = run([exe, "-j", "1", "-o", str(target), source.name], env)
        if not target.is_file() or source.read_text(encoding="utf-8") != code:
            raise RuntimeError("Missing build output or changed source")
    found = {}
    for key, raw in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", log):
        deps = {dep.strip() for dep in raw.split(",") if dep.strip()}
        if deps - ALLOWED:
            raise RuntimeError(f"Unexpected dependencies for {key}: {deps - ALLOWED}")
        found[key] = sorted(deps)
    for key in re.findall(r"'([^']+)' does not depend on any axioms", log):
        found[key] = []
    if set(queries) != set(found) or len(names) != len(found):
        raise RuntimeError("Incomplete kernel dependency reports")
    print(f"Checked {len(found)} theorems.", flush=True)
    return {"toolchain": version, "source_sha256_lf": hashlib.sha256(code.encode()).hexdigest(),
            "declarations": found}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="Lean 4.12.0 executable")
    parser.add_argument("--mathlib", type=Path, help="Built Mathlib v4.12.0 checkout")
    parser.add_argument("--module", choices=MODULES, help="By default, check both modules")
    args = parser.parse_args()
    for module in ([args.module] if args.module else MODULES):
        print(f"Checking {module}.lean", flush=True)
        previous = json.loads((ROOT / MODULES[module]).read_text(encoding="utf-8"))
        result = verify(args.lean, args.mathlib, module)
        for item in ("source_sha256_lf", "declarations"):
            if result[item] != previous[item]:
                raise RuntimeError(f"Report changed in {item}")
        print("Source and declarations match the reference audit.")
