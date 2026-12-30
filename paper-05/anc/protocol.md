# Paper 5 pilot protocol

Recorded locally on 28 December 2026, before running this pilot. The MgB₂ controls and their limitations were already known. This is an internal plan for an exploratory calculation.

## Question

At 300 K, can we bound the largest linearized pairing value compatible with two known row spectra and only the total interband coupling? Can knowledge of this total tighten the bound enough to be useful without enumerating the possible allocations? Pressure is absent from the equations. The program target is a bulk phase at 300 K and 101,325 Pa.

## Fixed inputs

Use the [earlier two-band construction](mgb2-two-gap/model.py) and its normalized four channels, in the order σσ, σπ, πσ, ππ. Keep the printed λ matrix. Choose the positive band weights in ratio 155 to 213 to enforce reciprocity with its rounded off-diagonal entries. Average the two normalized cross-channel shapes before restoring the printed couplings, as in that study.

- Primary input is the Golubov reconstruction. Use the Mitrović rendering as a correlated sensitivity check. Both have the same underlying theoretical origin.
- Replace each channel by point masses at the midpoints of bins of width 15 meV starting at zero, with all positive weights included. Keep each band's sum over destination bands in each bin. Keep only the integrated σπ coupling 0.213 and impose reciprocity. Hide its distribution across bins for all bounds.
- Use a principal section of the symmetrized, even, clean, zero-repulsion linearized operator with the full normal-state mass term. Use 16 positive fermionic frequencies per band. Repeat at 32 and repeat at 16 with 10 meV bins. Compute the original unbinned score separately at each section size to expose the compression error for the known allocation.

## Comparisons

Let κ be the largest algebraic eigenvalue of the pairing operator after subtracting the normal mass correction. Its linear threshold is 1. Scaling every coupling by the same positive factor scales κ equally. This is a mathematical sensitivity experiment, with fixed frequencies.

1. Compute the value for the hidden original binned allocation.
2. Obtain the largest possible value V over all feasible allocations by enumerating every vertex of the box of nonnegative, reciprocal allocations cut by the integrated coupling constraint. The affine operator has a convex largest eigenvalue. Each vertex has at most one coordinate off its bounds. Retain an attaining allocation.
3. Compute D by removing the interband penalty at fixed row sums. Compute S by retaining only its best constant Fourier-symbol floor from the band capacities and the total. Compute U by minimizing the penalty symbol pointwise in the Fourier variable under the same constraints and integrating it back into a matrix. The minimizing allocation may vary with this variable, which makes U a relaxation.
4. Report V, D, S, U, the reciprocal factors for reaching 1, the gap U/V − 1 and the reduction 1 − U/D. Compare U to S. Do not translate coupling factors into a material prescription.

## Decision and checks

Advance the method to further testing if the primary U is at least 10% lower than D and within 5% of V. These are pilot choices for practical discrimination. A missed target stays in the record. Report all sensitivities without changing the criteria.

Check row and coupling conservation, reciprocal balance, direct assembly against the penalty representation, recovery of the one-line transfer coefficients from the symbol, and agreement of the relaxed bound with V when the allocation is forced. Require original binned value ≤ V ≤ U ≤ S ≤ D to numerical tolerance 10⁻¹⁰. Inspect positive semidefiniteness of the difference between the true penalty and the relaxed penalty at the vertices. A violation stops interpretation. Numerical checks use binary64 arithmetic and give no interval certificate or infinite-tail guarantee.

### Before scoring, additional baseline

After locating the archived text of Siraj's Corollary 1, also record B, a finite adaptation. Replace each pair's single-band operator by its spectral norm, form the positive 2 by 2 comparison matrix with the density weights, and maximize its top eigenvalue over the same vertices. Require V ≤ B to the same tolerance. This adds a prior-art comparison and leaves the decision criteria unchanged.
