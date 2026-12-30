"""Offline reproduction for the manuscript. Run from any working directory."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ENV = dict(os.environ, PYTHONUTF8="1", OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1",
           BLIS_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1", OMP_NUM_THREADS="1")


def check_files():
    manifest = HERE / "SHA256SUMS"
    records = manifest.read_text(encoding="ascii").splitlines()
    paths = set()
    for row in records:
        digest, name = row.split("  ", 1)
        file = (ROOT / name).resolve()
        if not file.is_relative_to(ROOT) or name in paths:
            raise ValueError(f"Invalid manifest entry for {name}")
        if hashlib.sha256(file.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Checksum mismatch for {name}")
        paths.add(name)
    required = {"main.tex", "anc/replay.py", "anc/independent/certificates.csv",
                "anc/independent/optimal.csv", "anc/formal/PaperFive.lean", "anc/formal/Revision.lean"}
    if not required.issubset(paths):
        raise ValueError("Incomplete verification manifest")
    print(f"Matched {len(paths)} source, input and verification files.", flush=True)


def run(folder, *args):
    print(f"\n[{folder}] {' '.join(args)}", flush=True)
    subprocess.run([sys.executable, "-B", *args], check=True, cwd=HERE/folder, env=ENV)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true",
                        help="Check stored results, table inputs and tests without a full numerical replay")
    args = parser.parse_args()
    check_files()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise RuntimeError("Run with Python assertions enabled")
    run(".", "check_revision.py")
    run(".", "tables.py")
    for folder in (".", "validation", "decisions", "independent", "room-temperature"):
        run(folder, "-m", "unittest", "discover", "-s", ".", "-p", "test_*.py")
    run("independent", "audit.py")
    if args.quick:
        print("\nQuick checks passed. Full numerical replay and Lean rebuild skipped.")
        return
    for folder, scripts in [
        (".", ("pilot.py", "followup.py", "tail.py")),
        ("validation", ("compare.py", "stress.py")),
        ("decisions", ("decisions.py", "full_scan.py")),
        ("independent", ("certify.py", "optimal.py", "cone_check.py")),
        ("room-temperature", ("scale.py",)),
    ]:
        for script in scripts:
            run(folder, script)
    check_files()
    print("\nNumerical replay passed. The Lean rebuild is a separate command.")


if __name__ == "__main__":
    main()
