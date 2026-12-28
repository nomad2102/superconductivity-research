# Ancillary verification

The main theorems apply to explicitly finite systems. No command below requires a crystal calculation.

## Run the checks

From this directory, using Python 3.12 with NumPy, run

```
python -B replay.py
```

This checks file digests, the archived Lean sources and the declaration index against the recorded proof audit. It runs four exact rational programs, then recomputes the comparison counts and numerical solution residuals and checks the integer witnesses. It also re-exports all 210 records in memory and compares them to the Lean inputs. Allow several minutes. For the finite onset results alone, run `python -B replay.py --math-only` with standard Python. Neither command requires network access. Preserve the original file bytes and line endings.

| Program | Result checked |
|---|---|
| [interval.py](interval.py) | Main threshold, determinant coefficients, directed residual comparison and the obstruction for simpler methods |
| [independent.py](independent.py) | Independent construction from signed frequencies, determinant interpolation and a separate bound on the residual matrices |
| [branch.py](branch.py) | Normalized left and right vectors, signs, derivative, cubic coefficient and onset amplitude for the eight-frequency two-column case |
| [cutoffs.py](cutoffs.py) | Six additional frequency and repulsion windows from Table 1 |
| [panel](panel/README.md) | The 210-case comparison, exact classification and one extra boundary case |
| [formal](formal/README.md) | Lean proofs of the main results, all seven grid classifications and panel certificate checks |

The theorem rebuild and executable matrix replay are separate. In the [formal directory](formal/README.md), use Python to run `verify.py` with Lean 4.12.0 and Mathlib available, and `dense/dense.py` for the independent product comparison. The audit recorded in `formal/audit.json` is a dependency report. Only a rebuild invokes the kernel on the source proofs. The earlier three module-specific check scripts and text logs remain for comparison.

Check each strict inequality in the code using the original rational numbers or integers. Decimal output is for reading. The main determinant program uses row multilinearity. The independent version uses signed positive and negative frequencies, fraction-free determinants and polynomial interpolation. The cutoff extension reuses the independent determinant routine.

The [earlier comparison code](mgb2-grids/score.py) is a historical reference linked by the sealed panel protocol. Running that older study requires its original project files. It is not part of this replay.

No experimental inference or continuum extrapolation follows from the discrete tests. The exact arithmetic checks enforce explicit coefficient and witness inequalities. They do not prove that the input spectra describe a stable physical phase.
