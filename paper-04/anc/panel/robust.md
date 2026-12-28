# Sensitivity of the finite exclusions to rounding

[Portable verifier](robust.py) · [Integer radii](robust.csv) · [Connection to Lean](bridge.py) · [Main results](README.md)

**All 110 signed and 90 weighted exclusions survive simultaneous coefficient changes of at least 11,059 × 10⁻¹² per entry.** This is 22,118 half-steps of the final nearest-integer rounding. The smallest bound occurs for the 10 meV CaC₆ sensitivity model at 128 K with 64 positive frequencies. Among the eleven archive materials the minimum is 30,471 units, for Pb at 128 K and 64 frequencies. These are conservative lower bounds on tolerable absolute perturbations. They quantify rounding of the finite kernels, without estimating the errors in the underlying spectra or quadrature.

## What can vary

In the packed arrays each entry of every lag L and repulsion C is recorded in units 1/S with S = 10¹². Allow each entry to vary independently by any real value of magnitude at most p **in integer units**. Hold d, frequency count, band weights and certificates fixed. All expressions below use scaled A and B. Since A = Lnear + Lfar − C and B = Lnear − Lfar, the changes in A and B are bounded entrywise by 3p and 2p. For dimension m, D = S d + B1 changes by at most 2mp in each row. Enforce min B ≥ 2p for the nonnegative kernel assumption.

## Signed quadratic test

The balance wD − Bᵀw loses at most 2p(mw + 1 Σw) entrywise. For the integer quadratic form Q = 2 diag(wD) − WA − AᵀW, the absolute change is bounded entrywise by p times

    E = 4m W + 3(w 1ᵀ + 1 wᵀ).

Thus the row dominance margins of Y = RᵀQR decrease by at most p |R|ᵀ E |R| 1. This includes the diagonal term. Strictly positive margins give positive definiteness after perturbation. The verifier checks R is triangular with nonzero diagonal, using the archived proposals. For an integer margin a and integer loss b per unit, the maximum permitted integer step under the strict test is floor((a−1)/b). A non-strict comparison uses floor(a/b). Taking the minimum across all rows and constraints gives a valid common step.

## Weighted positive-part test

For witness v, put H = lcm(d). Clear positive denominators in each comparison. The slack in row i becomes

    S H vᵢ dᵢ − Σⱼ max( |Aᵢⱼ| vⱼ dᵢ − Bᵢⱼ vᵢ dⱼ, 0 ) H/dⱼ.

Absolute value and the positive part each have Lipschitz constant one. Thus the loss is at most p times Σⱼ (3vⱼdᵢ + 2vᵢdⱼ) H/dⱼ. Require strictly positive slack in every row. The signed and weighted columns use separate witnesses. A blank weighted entry means that the original weighted method did not exclude that case.

## Replay

Run `python -B robust.py` with NumPy in this folder. It reads only the local forecast, its digest, the packed coefficient archive and the triangular witnesses. It reconstructs the block matrices independently in frequency order, uses arbitrary-precision integers and writes the radii. The digest ties the coefficients to the initial forecast. The robustness analysis was added after observing the panel. It is separate from the formal proof.
