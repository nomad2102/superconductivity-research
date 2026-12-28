# Paper 4 in Lean

**Certifying the onset of nonzero solutions in finite Eliashberg equations with a one-sided cutoff**

Ivan Chukhryaev · Independent Researcher · [ORCID 0000-0002-9645-591X](https://orcid.org/0000-0002-9645-591X)

## What Lean checked

Lean 4.12.0 checked all five theorems, the general negative-determinant lemma and the solution classification in all seven rows of Table 1. The audit covers 257 named declarations across 77 source modules. Their proof terms use only propositional extensionality, classical choice and quotient soundness from the standard Lean axioms. The statements below describe the scope of this check.

## How to read the proof

Begin with [Article.lean](Article.lean). Its final theorem, `Gap.Article.onset_and_branch`, uses one threshold for both the global existence classification and the local square-root law. The same file states the two exclusion tests with their normalization already supplied. For the interval comparison, see `Gap.Separation.separation` in [SeparationTheorem.lean](SeparationTheorem.lean).

The [audit index](PaperFour.lean) lists the named declarations. The [audit report](audit.json) associates each source file with its SHA-256 digest and records the axiom dependencies reported by Lean. The detailed statements are in [FiniteOnset.lean](FiniteOnset.lean), [LocalBranch.lean](LocalBranch.lean) and [SeparationTheorem.lean](SeparationTheorem.lean). The input [Einstein model](Einstein.lean) fixes eight positive frequencies, with the Coulomb term applied to the first two columns. The [equations](Below.lean) use real functions x and y for the two components of a complex gap, with a shared normalization factor. The all-zero solution is always available. The question is whether any other solution exists.

The finite threshold is enclosed by the rationals 11562336601/10000000000 and 11562336602/10000000000. For every real coupling λ in [0, 2], the threshold separates two cases. At and below the threshold, zero is the only complex solution. Above it, there are opposite nonzero real solutions. Just above the threshold, the nonzero solutions differ only by an overall phase. In the phase with positive first coordinate the signs are +, +, +, +, +, −, −, −, and the leading square-root coefficient is strictly between 1.44846 and 1.44847. This result is about solutions of the discretized nonlinear equations. It does not establish a thermodynamic phase transition, a continuum limit or a transition temperature for any physical material.

## Map from the article to proofs

| Article | Lean entry points | Method |
|---|---|---|
| Finite model and determinant | [Onset](Onset.lean), [OnsetMatrix](OnsetMatrix.lean), [OnsetTransform](OnsetTransform.lean) | Exact elimination, polynomial identity and a unique sign change |
| Theorem 1, zero side | [WindowData](WindowData.lean), [Window](Window.lean), [Below](Below.lean) | A single rational witness covers the interval from 0 to 1.157 |
| Theorem 1, existence side | [SpinData](SpinData.lean), [PivotSpin](PivotSpin.lean), [TailRoot](TailRoot.lean), [FiniteOnset](FiniteOnset.lean) | Contraction of the last seven coordinates and the intermediate value theorem |
| Theorem 2 | [Strict](Strict.lean) | Strict negativity on every nonzero complex solution, hence exclusion under semidefiniteness |
| Theorem 3 | [Cofactor](Cofactor.lean), [Pivot](Pivot.lean), [PivotBox](PivotBox.lean) | Construct the left vector from an adjugate and a positive cofactor, including at zero determinant |
| Lemma 4 | [DegreeIntegral](DegreeIntegral.lean), [Degree](Degree.lean) | A direct integral proof for arbitrary finite dimension and the paper's assumptions on d and B |
| Section 3 example | [TwoCoordinate](TwoCoordinate.lean) | Check the residual margin, exclusion, and failure of the other conditions in a two-coordinate system |
| Theorem 5 | [OnsetBranch](OnsetBranch.lean), [OnsetLocal](OnsetLocal.lean), [LocalBranch](LocalBranch.lean) | Normalization, local injectivity, signs and a uniform square-root error estimate |
| Theorem 6 | [SeparationTheorem](SeparationTheorem.lean), [SeparationExample](SeparationExample.lean), [SeparationTables](SeparationTables.lean) | Three comparison obstructions, positivity certificates and enclosure traces |
| Table 1, six additional systems | [CutoffSchur](CutoffSchur.lean), [CutoffTable](CutoffTable.lean), [GridChecks](GridChecks.lean), [GridNumbers](GridNumbers.lean), [TableOne](TableOne.lean) | Six determinant brackets, uniqueness, complex exclusion including equality and nonzero real solutions above onset through coupling 2 |
| Panel records | [PanelNumbers](PanelNumbers.lean), [PanelData](PanelData.lean), [PanelMeaning](PanelMeaning.lean) | Dimensions, packed coefficient order, root centers and normalization brackets, row budgets, labels and counts |
| Panel implications | [AppliedSigned](AppliedSigned.lean), [AppliedBall](AppliedBall.lean), [AppliedVariation](AppliedVariation.lean), [PanelCorollary](PanelCorollary.lean), [PanelPerturb](PanelPerturb.lean), [AppliedPanel](AppliedPanel.lean) | Real bounds sufficient for each conclusion, with explicit assumptions about the products and approximations |

## Proof choices

### Exclusion

The real quadratic form in [Gap](Gap.lean) equals its symmetric part on each real vector. The Hermitian value on a complex vector is the sum of the two real values. The strict argument in [Strict](Strict.lean) adds a midpoint to the finite potential construction. This retains a strictly positive remainder at an active coordinate without using a logarithm or an integral.

The single-coordinate test uses column dominance along a continuous path with one replaced column. Its determinant stays positive. The corresponding row of the adjugate yields the required left vector after division by that positive cofactor. The determinant of the full matrix may be zero.

The eight-frequency calculation uses a different set of comparison vectors from the manuscript. A rough row bound and one enclosure step suffice. Convexity of the weighted absolute sums and affinity of the other expressions pass the certificate from two endpoints to their entire interval.

### Existence

The general proof is `Gap.Degree.opposite_sign`. For the real force, the i-th component has the sign of the i-th coordinate and magnitude at least one once that coordinate is sufficiently large in absolute value. The integral in Appendix A detects a zero with nonnegative Jacobian determinant. If the determinant at zero is negative, the zero just detected must be elsewhere. Oddness gives the opposite solution. This proves the implication without having to develop general Brouwer degree theory.

There is also a second proof in the eight-frequency example. Fix the first real gap x. Normalize each remaining pair of field components to a unit vector. The row bounds ensure that a clipped version of this map has a fixed point which also solves the original tail equations. In a weighted maximum norm the contraction factor is at most 9/10. Its fixed point varies continuously with x.

Pair the full residual along this continuous family with a row of the adjugate. For small positive x the sign agrees with the determinant, which is negative. For sufficiently large x the positive diagonal term dominates. A positive zero follows by continuity and oddness gives an opposite solution.

### Local branch

After rotation divide the gap by its positive first coordinate. Keep both the normalization factors and the squared first coordinate as additional variables. The equations are polynomial in these variables. A matrix of divided differences gives an exact identity between two states. Invertibility at onset and compactness control the entire family of nearby solutions. The coefficient bounds use integer enclosures of the left and right null vectors. The error is bounded by a constant times the coupling difference times its square root.

### Why the separation result requires two checks

Showing that a method passed while a computer search failed to find weights for another method would leave open whether better weights exist. The proof uses explicit vectors to rule out the other three comparisons for every admissible positive weighting. The successful side checks 55 enclosure steps and 10 endpoint positive-definiteness certificates. The methods separate on this constructed asymmetric system. The separate material-derived panel in the article does not show the same advantage.

### Additional truncations

The general argument for Table 1 appears in [TableOne](TableOne.lean). Each theorem gives a single real threshold for one pair of frequency count and cutoff. For example, `onset32C6` treats 32 positive frequencies with repulsion on six columns. The two sides of the classification quantify over every real coupling in the stated range. The proof uses normalized adjugate rows and a bound on the change of the linearization. The independent Python program checks the printed polynomial coefficient indices. These indices are not needed for the Lean proof of the brackets.

### Panel scope

[PanelData](PanelData.lean) verifies the full Cartesian product of 15 input settings, two grids and seven temperatures. The 15 settings represent 12 material inputs with extra sensitivity settings. Of the 210 records, 110 have signed exclusion certificates, 90 of those also have clipped certificates, and the remaining 100 have nonzero certificates. The two zero-only lists each contain 55 cases. Their differences are AlV3 at 2 K and Pb at 4 K. The extra 128-frequency follow-up is separate.

The following checks have different scopes.

1. **Lean kernel.** `Gap.Panel.checked` checks the finite records exported in PanelSetA through PanelSetG. `Gap.Panel.complete` computes the counts and `Gap.Panel.changed` proves the two changes. The kernel checks arithmetic on the supplied row totals. Short elaborators construct equality proofs of closed Boolean tests by reflexivity. The ordinary kernel checks each equality.
2. **Mathematical implications.** `Gap.Panel.classified` connects the two branches to the actual gap equations, conditional on `ProductBounds`. The zero-only implication requires the signed matrix identities. The nonzero implication requires center displacement, a bound on the preconditioned Jacobian at the center and a bound on its variation. The local proof supplies existence and uniqueness inside the indicated box. It does not imply global uniqueness.
3. **Executable verification.** [PanelProducts.lean](dense/PanelProducts.lean) recomputes the integer matrix products, comparing every row against the same records. The [driver](dense/dense.py) checks the spectral coefficient and center arrays as it loads the witnesses. The second [Python calculation](panel4generate.py) regenerates the exported records from the data and compares them to the files. These executions do not supply proof terms for the product identities or certify every rounding step in the transfer to real bounds. Treating the physical classifications as 210 unconditional kernel theorems would overstate the evidence.

No check here establishes that the original spectra or experimental inputs are accurate. The models are finite, and neither the existence of a solution nor its exclusion determines a thermodynamic phase.

## Reproduce

Use Lean 4.12.0, Mathlib v4.12.0 and Python 3.12. The project contains source files and an audit report. Keep the file bytes unchanged to compare digests. Run the following in the extracted directory.

~~~text
lake update
lake exe cache get
python -B verify.py --report local-check.json
~~~

To check the archived products as well, run the following from the same directory with NumPy installed. Keep the bundled panel folder in place. It is inside the proof folder for the standalone ZIP and alongside it in the manuscript packages.

~~~text
python -B panel4generate.py
python -B dense/dense.py
~~~

The second command builds a temporary executable from the two Lean files for the integer calculations. It uses the compiler supplied with Lean. Use `--interpret` to run the Lean interpreter instead. Both commands are offline with dependencies installed. Product replay and the theorem audit are separate runs.

The verifier compiles each module in dependency order with one Lean worker. It places new object files in a fresh temporary directory. It queries the dependencies of the designated declarations and checks them against propositional extensionality, classical choice and the quotient axiom. The proof terms require no external solver or native decision procedure. Compilation may take substantial time on a machine with limited memory. A prepared local Mathlib checkout can also be supplied with the --mathlib and --lean options.

To compare a fresh check to the included report, compare the sources and declarations fields. The toolchain string includes machine-specific details.

## Author and disclosure

Ivan Chukhryaev holds a master's degree in applied physics from Columbia University and a bachelor's degree in physics and mathematics from Vanderbilt University. He presents this work independently.

The paper and this proof development used generative AI. The formal checks apply to the stated definitions. Independent human review of their correspondence to the intended model remains valuable.
