# Certifying the onset of nonzero solutions in finite Eliashberg equations with a one-sided cutoff

**Ivan Chukhryaev**  
Independent Researcher · [ORCID 0000-0002-9645-591X](https://orcid.org/0000-0002-9645-591X)

[Manuscript](paper.pdf) · [LaTeX](main.tex) · [Proofs and replay instructions](anc/README.md)

A numerical gap close to zero can be hard to interpret. This study gives ways to prove that zero is the only solution or that a nonzero solution exists in a specified finite set of equations.

## Results

- In an eight-frequency Einstein model with repulsion in two columns, the exact threshold lies strictly between 1.1562336601 and 1.1562336602. The sign-changing branch near onset is unique up to a common phase.
- In that model the squared residual gives an exclusion on the entire interval [1.15, 1.15622] where three simpler comparisons fail. Table 1 also checks changes in the number of frequencies and the width of the repulsion window.
- A separate panel of 210 correlated finite systems from 12 material inputs has 110 zero-only and 100 verified nonzero cases. Here two simpler tests tie the residual method. The panel does not identify equilibrium phases or predict material transition temperatures.

## Formal verification

The [proof guide](anc/formal/README.md) maps the claims to Lean 4.12.0. It includes a direct integral proof of the negative-determinant lemma and checks both sides of the threshold in all seven truncations. The [audit report](anc/formal/audit.json) records the dependencies of 257 named declarations across 77 modules.

The 210 material records are finite inputs. The kernel checks their certificate inequalities and the exact counts. A separate [Lean program](anc/formal/dense/PanelProducts.lean) recomputes all the dense products used in those inequalities. The formal implications for actual solutions state the required matrix and approximation bounds explicitly. Input conversion and the numerical product run are separate evidence.

## Reproduce

From this directory run `python -B anc/replay.py --math-only` to check the finite thresholds, local branch and comparison examples with the Python standard library. Run `python -B anc/replay.py` with NumPy installed to include the full panel. Python 3.12 was used for the release checks. The numerical replay also checks that the archived coefficients and integer witnesses reproduce the exported panel records. No electronic-structure executable or network service is required. The optional [Lean rebuild](anc/formal/README.md) has separate requirements.

The paper uses a self-contained LaTeX source with an inline bibliography. Build with `tectonic main.tex` or two passes of pdfLaTeX with the standard packages declared in the preamble. The archived reading copy is paper.pdf.

## Author

Ivan Chukhryaev holds a master's degree in applied physics from Columbia University and a bachelor's degree in physics and mathematics from Vanderbilt University. The work is presented independently. The manuscript describes the use of generative AI and the scope of the proof checks.
