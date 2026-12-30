# Rebuilding the Lean proofs

| Source | Recorded declarations | Dependency report |
| --- | ---: | --- |
| [PaperFive.lean](PaperFive.lean) | 68 | [audit.json](audit.json) |
| [Revision.lean](Revision.lean) | 6 | [audit-revision.json](audit-revision.json) |

Both modules use Lean 4.12.0 and [Mathlib v4.12.0](https://github.com/leanprover-community/mathlib4/tree/v4.12.0). With the pinned toolchain available through Lake and Python 3.12 installed, run the following commands from this directory. Initial setup needs network access to fetch the dependencies and cache.

~~~text
lake update
lake exe cache get
python -B verify.py
~~~

For an existing, built Mathlib v4.12.0 checkout, supply its directory and the matching Lean binary. Substitute the paths for your installation.

~~~text
python -B verify.py --mathlib /path/to/mathlib --lean /path/to/lean
~~~

The [verifier](verify.py) checks the Lean version and rebuilds each proof with a single worker. Object files go to a temporary directory. For each module it compares the LF-normalized source hash and the dependencies reported by Lean against the archived report. The only permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. Use `--module PaperFive` or `--module Revision` to check one module. The [numerical replay](../README.md) checks the stored records without rebuilding the proofs.

## What the first module proves

- [Finite comparison](../derivation.md). `fourier` integrates the symbol directly using the derivative of a primitive for signed integer lags. With $z=E/(2 k_B T)$, the coefficient is $z^2/(z^2+(k\pi)^2)$. `gram` and `orthogonal` give the folded kernel and the diagonal for a constant symbol. The mode leaves the factor of two outside the square. `penalty_lines` identifies the integral of the squared wave with the sum of folded quadratic forms.
- `minimum_exists` needs one feasible allocation. The feasible set fixes the total and constrains each mass between zero and its supplied capacity. `greedy` verifies any feasible result that fills all bins below a cost threshold and leaves all bins above it empty. `envelope_continuous` proves continuity of the minimum value even when the chosen allocation changes.
- `block_identity` expands one reciprocal frequency pair. `interband` compares the physical, envelope, scalar and unpenalized quadratic forms on the same vector. The arbitrary common base can include both original diagonal mass corrections. `spectral_chain` takes the four values as least upper bounds over the indicated test set and proves $V\le U\le S\le D$. For the Rayleigh interpretation take the test set to be the unit sphere. The identification with a numerical eigensolver is outside this theorem.
- [Within-bin comparison](../followup.md). `within_bin` proves the multiplicative bound directly with hyperbolic inequalities for any two positive parameters at distance at most $\delta$, where $\delta=w/(4 k_B T)$. `resolved_bins` lifts it to arbitrary finite families of lines in each bin, given nonnegative masses and feasible bin sums. The actual row operators can be kept in the common base. Arbitrary continuous energy measures have yet to be formalized.
- [Tail](../tail.md). `Tail.row_decay` proves inverse-square decay for a finite row from its second moment bound. `Tail.front_lags` and `Tail.back_lags` count the folded cross lags. `Tail.cancel_mass` subtracts the full normal mass in a sufficiently long finite section. `Tail.after_lag` and `Tail.from_lag` telescope finite sums under the inverse-square bound. `Tail.front_row`, `Tail.back_row` and `Tail.tail_row` bound the corresponding lag windows with the stated constants. `Tail.schur` permits a signed diagonal. `Tail.rectangular` proves the squared cross estimate from nonnegative entries and the two weighted row bounds. `Tail.finite_support` combines these block hypotheses with a uniform head bound to give the claimed square-root expression, including zero coupling.
- `Tail.interaction_formula` gives the density-of-states factor and `Tail.interaction_symm` derives symmetry from reciprocity. `Tail.weighted_row` and `Tail.kernel_row` recover the folded physical row before and after the normal subtraction. `Tail.physical_front`, `Tail.physical_back` and `Tail.physical_tail` apply the lag estimates to these matrix rows.
- `Tail.physical_section` gives the ceiling for any finite number of bands and any tail length. The parameter $a$ need only bound the displayed front-row expression at every head index, so its finite maximum is admissible. `Tail.physical_dense` passes the inequality to every vector by closedness of the comparison set, given continuous forms agreeing on a dense family of finite tests.

## What the second module adds

The six declarations in [Revision.lean](Revision.lean) concern Sections 6 and 7. Each uses hypotheses stated explicitly in Lean.

- `block_bound` proves the determinant implication for a two-dimensional quadratic form. `fixed_assignment` specializes it to the rounded head, tail and mixed bounds for the Al20 example. `scaling` checks the strict threshold separation under common scale factors from 0.989 to 1.005. The input inequalities come from the [enclosures](../independent/certificates.csv) and [rational checks](../separation.py).
- `pair_bound` proves a scalar comparison. `weighted_comparison` sums it on finite sets in scaled coordinates. `comparison_tight` shows equality at the prescribed direction for the low-energy assignment. The [full optimality argument](../independent/optimal.md) also needs eigenvector localization and a separate second-eigenvalue test.

## Scope

Section 8 of the [manuscript](../../main.tex) lists the formal hypotheses and omissions. The analytical construction of the infinite operator, the decreasing-vector and uncertainty arguments, and the finite optimality test as a whole remain outside these two modules.

The proof concerns analytic inequalities. It does not verify numerical integration, cost crossing searches, enumeration, the pair-norm benchmark, source spectra, or any table entries. The physical estimate takes reciprocal nonnegative transfers, the moment or decay bounds and a head estimate as input. It applies uniformly over finite tail lengths. The density theorem assumes that a continuous full form and squared norm agree with the finite sections on a dense test set. Constructing a bounded operator on the specific infinite sequence space and verifying those assumptions there remain open in this formalization.
