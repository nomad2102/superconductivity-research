# Bounds and numerical checks for superconductivity research

**Ivan Chukhryaev**  
*Independent Researcher* · [ORCID iD 0000-0002-9645-591X](https://orcid.org/0000-0002-9645-591X)

Ivan Chukhryaev holds a master's degree in applied physics from Columbia University and a bachelor's degree in physics and mathematics from Vanderbilt University.

Three preprints examine what can be inferred from incomplete spectra, finite electronic grids and finite samples. None of the studies identifies a room-temperature, ambient-pressure superconductor.

| Paper | Manuscript | Source | Reproduction instructions |
| --- | --- | --- | --- |
| 1 · A finite certificate for the spectral-area bound in linearized Eliashberg theory | [PDF](paper-01/paper.pdf) | [LaTeX](paper-01/main.tex) | [Lean and Python](paper-01/anc/README.txt) |
| 2 · Predicting the smearing sensitivity of the MgB₂ E₂g mode from three electronic spectra | [PDF](paper-02/paper.pdf) | [LaTeX](paper-02/main.tex) | [Crystal calculations](paper-02/anc/README.txt) |
| 3 · Exponential sampling costs for midpoint pair correlations in the attractive Hubbard model | [PDF](paper-03/paper.pdf) | [LaTeX](paper-03/main.tex) | [Transfer matrices and sampling](paper-03/anc/README.txt) |

## What the results mean

**Paper 1** narrows a certified upper bound within a specified linearized pairing model. Rounding its area coefficient up to 0.2309 left the observed screening decisions unchanged when the moment factor was fixed.

**Paper 2** tests a forecast of how a computed boron vibration responds to numerical broadening. Two grids that appeared to agree separated by 81.50 cm⁻¹ at the narrower width. The forecast captured the reversal and missed the size of the gap by 1.82 cm⁻¹.

**Paper 3** proves that a specified direct estimator of a pair correlation can require exponentially many draws as a finite system cools. It also tests a joint sampler on small systems. The separate comparison of archived time means and responses does not identify how those data were processed.

## Reproducing the results

Each paper directory contains the reading copy, the top-level LaTeX source and an `anc` directory of supporting files. Each manuscript includes a plain-language explanation, references, limitations and an account of AI assistance. External datasets and software are documented in the associated instructions.

From the repository root, run the following checks with Python 3.12. Paper 3 uses NumPy and was tested with version 2.3.5. The first four commands check the rational certificates and screening data. The additional formal proof uses Lean and Mathlib 4.12.0.

~~~text
python -B paper-01/anc/verify.py
python -B paper-01/anc/independent.py
python -B paper-01/anc/match.py
python -B paper-01/anc/recount.py
python -B paper-02/anc/analysis.py
python -B paper-03/anc/verify.py
~~~

The last command runs the model checks. To include the comparison with the bilayer plotting data, pass the unmodified external ZIP path as described in the [Paper 3 instructions](paper-03/anc/README.txt).

To typeset a manuscript, change to its directory and run `tectonic main.tex`. The result is main.pdf. The supplied reading copy is paper.pdf. A first build may need network access for TeX resources.

The root SHA256SUMS file records the bytes of the distributed files before local builds or changes.
