# Bounds and numerical checks for superconductivity research

**Ivan Chukhryaev**  
*Independent Researcher* · [ORCID iD 0000-0002-9645-591X](https://orcid.org/0000-0002-9645-591X)

Ivan Chukhryaev holds a master's degree in applied physics from Columbia University and a bachelor's degree in physics and mathematics from Vanderbilt University.

Five preprints examine what we can infer about superconductivity from incomplete spectra, finite grids, sampled correlations and nonlinear gap equations. None of the studies identifies a room-temperature, ambient-pressure superconductor.

| Paper | Manuscript | Source | Reproduction instructions |
| --- | --- | --- | --- |
| 1 · A finite certificate for the spectral-area bound in linearized Eliashberg theory | [PDF](paper-01/paper.pdf) | [LaTeX](paper-01/main.tex) | [Lean and Python](paper-01/anc/README.txt) |
| 2 · Predicting the smearing sensitivity of the MgB₂ E₂g mode from three electronic spectra | [PDF](paper-02/paper.pdf) | [LaTeX](paper-02/main.tex) | [Crystal calculations](paper-02/anc/README.txt) |
| 3 · Exponential sampling costs for midpoint pair correlations in the attractive Hubbard model | [PDF](paper-03/paper.pdf) | [LaTeX](paper-03/main.tex) | [Transfer matrices and sampling](paper-03/anc/README.txt) |
| 4 · Certifying the onset of nonzero solutions in finite Eliashberg equations with a one-sided cutoff | [PDF](paper-04/paper.pdf) | [LaTeX](paper-04/main.tex) | [Lean proofs and numerical checks](paper-04/anc/README.md) |
| 5 · Bounding multiband Eliashberg pairing with incomplete interband spectra | [PDF](paper-05/paper.pdf) | [LaTeX](paper-05/main.tex) | [Pairing bounds and Lean proofs](paper-05/anc/README.md) |

## What the results mean

**Paper 1** narrows a certified upper bound within a specified linearized pairing model. Rounding its area coefficient up to 0.2309 left the observed screening decisions unchanged when the moment factor was fixed.

**Paper 2** tests a forecast of how a computed boron vibration responds to numerical broadening. Two grids that appeared to agree separated by 81.50 cm⁻¹ at the narrower width. The forecast captured the reversal and missed the size of the gap by 1.82 cm⁻¹.

**Paper 3** proves that a specified direct estimator of a pair correlation can require exponentially many draws as a finite system cools. It also tests a joint sampler on small systems. The separate comparison of archived time means and responses does not identify how those data were processed.

**Paper 4** shows when a finite set of gap equations has a nonzero solution. In one eight-frequency model, the threshold lies between 1.1562336601 and 1.1562336602. At coupling 1.20, increasing the grid from eight to sixteen frequencies changes the result from a nonzero solution to zero alone. The [paper overview](paper-04/README.md) explains what these finite calculations can establish.

**Paper 5** shows how much the distribution of interactions between bands can matter. In one reconstructed example at 45 K, two assignments with the same totals fall on opposite sides of the pairing threshold. At 300 K, even the best reassignment raises the score by less than 0.667% on each of nine reconstructed panels. The [paper overview](paper-05/README.md) explains the model and its limits.

## Reproducing the results

Each paper directory contains the reading copy, the top-level LaTeX source and an `anc` directory of supporting files. Each manuscript includes a plain-language explanation, references, limitations and an account of AI assistance. External datasets and software are documented in the associated instructions.

From the repository root, run the following checks with Python 3.12. Papers 3, 4 and 5 use NumPy. Papers 3 and 5 were tested with NumPy 2.3.5. The first four commands check the rational certificates and screening data for Paper 1. The formal proofs for Papers 1, 4 and 5 use Lean and Mathlib 4.12.0.

~~~text
python -B paper-01/anc/verify.py
python -B paper-01/anc/independent.py
python -B paper-01/anc/match.py
python -B paper-01/anc/recount.py
python -B paper-02/anc/analysis.py
python -B paper-03/anc/verify.py
python -B paper-04/anc/replay.py
python -B paper-05/anc/replay.py --quick
~~~

The Paper 3 command runs the model checks. To include the comparison with the bilayer plotting data, pass the unmodified external ZIP path as described in the [Paper 3 instructions](paper-03/anc/README.txt).

The Paper 4 replay checks all seven onset brackets and 210 material-derived systems. The [Lean guide](paper-04/anc/formal/README.md) gives separate commands to rebuild the proofs and recompute the integer matrix products. Lean proves the solution classifications for the seven truncations. For the 210 systems, the proofs check the certificate inequalities and state the matrix and error bounds needed to infer the outcomes.

The Paper 5 quick check verifies the archived results, table inputs and proof records and runs the regression tests. Run `python -B paper-05/anc/replay.py` for the full offline numerical replay, including all 270 panel–temperature pairs. The [Lean guide](paper-05/anc/formal/README.md) describes the analytical statements checked in two modules and the limits of those proofs.

To typeset a manuscript, change to its directory and run `tectonic main.tex`. The result is main.pdf. The supplied reading copy is paper.pdf. A first build may need network access for TeX resources.

The root SHA256SUMS file records the bytes of the distributed files before local builds or changes.
