"""Rebuild the Paper 4 sources with the ordinary Lean kernel and audit their dependencies."""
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
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BAD = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx|ofReduceBool|extern|run_tac)\b")
AUDIT = re.compile(r"'([^']+)' depends on axioms: \[([^]]*)\]")

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def graph():
    files = {p.stem: p for p in ROOT.glob("*.lean")}
    imports = {}
    for name, path in files.items():
        code = path.read_text(encoding="utf-8")
        if BAD.search(code):
            raise ValueError("Check proof shortcuts in " + name)
        mods = re.findall(r"^import +([A-Za-z0-9_.]+)\s*$", code, re.M)
        imports[name] = [n for n in mods if not n.startswith(("Mathlib.", "Lean.", "Std.")) and n not in {"Lean", "Std"}]
    order = []
    def visit(mod, stack):
        if mod in order:
            return
        if mod in stack:
            raise ValueError("Import cycle at " + mod)
        for dep in imports[mod]:
            visit(dep, stack + [mod])
        order.append(mod)
    visit("PaperFour", [])
    if set(order) != set(files):
        raise ValueError("Unreferenced files: " + str(set(files) - set(order)))
    return order, imports

def audit(text, name):
    if re.search(r"\berror:|sorryAx|declaration uses 'sorry'|ofReduceBool|Lean\.trustCompiler", text):
        raise RuntimeError("Failed audit for " + name)
    results = {}
    for declaration, raw in AUDIT.findall(text):
        axioms = set(a.strip() for a in raw.split(",") if a.strip())
        if axioms - ALLOWED:
            raise RuntimeError("Unexpected axioms for " + declaration + ": " + str(axioms))
        results[declaration] = sorted(axioms)
    for key in re.findall(r"'([^']+)' does not depend on any axioms", text):
        results[key] = []
    return results

def config(args):
    env = dict(os.environ, LEAN_NUM_THREADS="1", PYTHONUTF8="1")
    if args.mathlib:
        lake = args.mathlib.resolve() / ".lake"
        libs = [lake / "build/lib"] + [p / ".lake/build/lib" for p in sorted((lake/"packages").iterdir())]
        paths = [str(p) for p in libs if p.is_dir()]
    else:
        env_dump = subprocess.check_output(["lake","env",sys.executable,"-c",
            "import os;print(os.environ['LEAN_PATH'])"],text=True,cwd=ROOT,env=env).strip()
        paths = [str((ROOT / p).resolve()) for p in env_dump.split(os.pathsep) if p]
    lean = str(args.lean.resolve()) if args.lean else shutil.which("lean")
    if not lean:
        raise RuntimeError("Set up the Lean toolchain or supply --lean")
    version = subprocess.check_output([lean,"--version"],text=True,cwd=ROOT,env=env).strip()
    if "version 4.12.0," not in version:
        raise RuntimeError("Expected Lean 4.12.0, found " + version)
    print(version,flush=True)
    return lean,paths,env,version

def verify(args):
    order, imports = graph()
    lean,paths,env,version = config(args)
    report = {"toolchain": version, "sources": {}, "declarations": {}}
    with tempfile.TemporaryDirectory(prefix="finite-gap-") as td:
        build = Path(td)
        env["LEAN_PATH"] = os.pathsep.join([str(build),*paths])
        for name in order:
            src = ROOT / (name + ".lean")
            target = build / (name + ".olean")
            before = digest(src)
            print("Checking",name,flush=True)
            proc = subprocess.run([lean,"-j","1","-o",str(target),src.name],
                cwd=ROOT,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                encoding="utf8",errors="replace")
            if proc.returncode or not target.is_file() or before != digest(src):
                print(proc.stdout,flush=True)
                raise RuntimeError(name + " failed to build or its source changed")
            findings = audit(proc.stdout,name)
            n = src.read_text(encoding="utf8").count("#print axioms ")
            if len(findings) != n:
                raise RuntimeError("Missing axiom reports in " + name)
            report["sources"][name] = {"sha256":before, "imports":imports[name]}
            report["declarations"].update(findings)
    required = set(re.findall(r"^#print axioms (\S+)",(ROOT / "PaperFour.lean").read_text(encoding="utf8"),re.M))
    if set(report["declarations"]) != required:
        raise RuntimeError("Audit declarations do not match the project index")
    for key in ("Gap.finite_onset","Gap.semidefinite_exclusion","Gap.single_coordinate",
                "Gap.Local.local_branch","Gap.Separation.separation",
                "Gap.Degree.opposite_sign","Gap.Panel.checked","Gap.Panel.complete",
                "Gap.Panel.zero_of_products","Gap.Panel.nonzero_of_bounds",
                "Gap.Grid.onset4C2","Gap.Grid.onset8C6","Gap.Grid.onset16C2",
                "Gap.Grid.onset16C6","Gap.Grid.onset32C2","Gap.Grid.onset32C6"):
        if key not in report["declarations"]:
            raise RuntimeError("Missing " + key)
    print(len(order),"modules,",len(report["declarations"]),"audited declarations",flush=True)
    archive = ROOT / "audit.json"
    if archive.is_file():
        saved = json.loads(archive.read_text(encoding="utf8"))
        for section in ("sources","declarations"):
            if report[section] != saved[section]:
                raise ValueError("Rebuild differs from the reference audit for " + section)
        print("Source hashes and reported dependencies match the archived audit.",flush=True)
    if args.report:
        args.report.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n",encoding="utf8",newline="\n")
    return report

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib",type=Path,help="An existing Mathlib 4.12.0 checkout with its built dependencies")
    parser.add_argument("--lean",type=Path,help="Exact path to the Lean 4.12.0 executable")
    parser.add_argument("--report",type=Path,help="Write a JSON report on success")
    verify(parser.parse_args())