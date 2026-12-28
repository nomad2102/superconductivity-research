# Prospective transfer test of two gap exclusions

22 December 2026 UTC. Freeze before constructing a kernel, computing scores or solving gaps in this study. This is a local timestamped procedure. The input archive was previously used for different studies in this workspace.

## Inputs

- Use every one of the 11 archived first-principles spectra in materials/epw except the MgB₂ development compound. Check the raw file hash against the archive index. Take the first smearing, 500-point mean-spacing quadrature in meV, and require that integrating the coupling matches the first integrated column to relative tolerance 10⁻⁵. No choice of favorable smearing, temperature or case.
- Separately attempt the published three-band CaC₆ spectra in arXiv:1108.2800, Fig. 1 and Table I. Prefer vector paths in the original figure. Use each published coupling as the integral and the corresponding plotted line as the shape. Check whether direct integration of those shapes agrees with the table and whether the direction of the DOS weighting is consistent. If exact paths cannot be recovered, retain the table as a separate multiband sensitivity model with a common Einstein energy 10, 50 and 170 meV, covering the low and high features described in the paper. Label any such approximation explicitly. No artificial block decomposition.

## Fixed model and decision rules

Use 2, 4, 8, 16, 32, 64 and 128 K. Set the repulsion μ* = 0.13 across the full finite grid, with columns distributed by the DOS fractions in multiband models. Define C = 2μ* times each destination fraction. Use 32 positive frequencies and repeat with 64. The cutoff therefore changes with T and N. These are discrete model tests and do not fit or estimate a physical transition. Round the dimensionless lag coefficients and Coulomb entries to the nearest 10⁻¹² before all tests. Preserve both digits and units in the evidence. Require finite, nonnegative, monotone lags.

Evaluate each complete material kernel. Before opening nonlinear gap outputs, save predictions for all eligible inputs and freeze them with hashes. Keep numerical failures as inconclusive. Use exactly the [existing comparison](../mgb2-bound-novelty/gain.py) with unit start and eight updates and the [signed residual procedure](../mgb2-bound-novelty/signed_residual.py) with its corrected balance requirement, two weight proposals and numerical checks. Use DOS weights or 1 for a scalar.

Comparators are the static weighted test with M=2L(0)+C, the absolute frequency matrix with 100 positive power steps, the unweighted mass-renormalization test, the same-enclosure one-step and two-step absolute comparisons from [the earlier analysis](../mgb2-grids/score.py), and the simpler signed quadratic test without the residual, using its own balance gate. Keep the signed linearization as a diagnostic and distinguish reciprocal from directed inputs. For isotropic kernels, check the signed positive-definiteness conclusion by integer congruence and strict diagonal dominance on the rounded coefficients. Check positive mass-renormalization exclusions via integer positive weights if feasible. Assess incremental coverage above the strongest simpler tests, including any ties or losses.

## Independent solutions

Solve the real finite equations from uniform 1 and 10 meV seeds with unmixed residual threshold 10⁻¹⁰ meV, mixing 0.5 and at most 30,000 iterations per seed. Rebuild the kernel independently for the solve. Verify direct sums and require both converged seeds to fall below 10⁻⁵ meV in largest absolute gap over all frequencies and bands for a numerical zero. Distinguish mixed classifications, nonconvergence and any excluded nonzero solutions. Report across both truncations and keep all outputs, including misses. Common spectra, repeated temperatures and different cutoffs are correlated.
