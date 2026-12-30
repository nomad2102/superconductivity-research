# Can changing just the interband spectra close the gap at 300 K?

Across these nine specific reconstructed panels, even the best reassignment can improve the full pairing score by **less than 0.667%** relative to the reconstructed assignment on its own panel. The relative gain uses the subtracted score from Section 2 of Paper 5. Dividing by the renormalization factor preserves the threshold but can change the percentage away from it. The largest model score remains below **0.132052**, against a threshold of one. This gives a scale for what changing the missing information could accomplish.

These are eight compositions. Al0 and C0 trace different drawings of the undoped calculation. The result does not extend to all spectra for these materials, other mechanisms, or chemicals outside these examples. The separate undoped benchmark in Table 4 has different inputs and is not part of this panel.

## Fixed-energy scale check

Keep the line energies, temperature, partial densities and zero-repulsion model fixed. Multiply all channel weights by a common positive number g, so the known rows and pair totals scale by g. This changes the problem in a controlled way. It multiplies the pairing and mass terms in the subtracted operator by g and bijectively maps the feasible assignments onto those of the scaled problem. The multiplier at which the best achievable score reaches one is 1/V, with V the supremum before scaling. Equivalently this is the infimum of the multipliers allowing scores above one. If L ≤ V ≤ U with L positive, then 1/U ≤ 1/V ≤ 1/L.

The closest of the nine panels under this convention is **5% carbon substitution**. The all-frequency multiplier is between **7.57279 and 7.57303**. Couplings and vibration energies would ordinarily change together, and other physics could enter well before such a scale factor. This is a mathematical sensitivity test. It does not establish a materials-design target, a sevenfold change in temperature, or a mechanism for realizing the multiplier.

[Full directed intervals](scale.csv) include the original assignment, the comparison without the optimizer test, and the final bounds. The upper bound on fractional gain in each row is 100 × (best upper score / original lower score − 1). All reciprocals and gain ratios are formed before final outward rounding.

## Audit trail

The calculation uses the same [exact decimal reconstruction](../independent/models.py) and [finite optimality argument](../independent/optimal.md). This is an additional examination of all nine nominal 300 K panels, beyond the earlier 93 two-band settings near the threshold. The earlier choice of a unit rank-one subtraction made the absolute off-diagonal bound too loose here. A coefficient of 1/8 preserves the restriction to the orthogonal complement because the projection vanishes there. It also keeps the diagonal correction test sharp. This coefficient was chosen after inspecting numerical diagnostics. The resulting proof uses directed bounds regardless of how that positive coefficient was chosen.

All eight two-band cases passed the sign, localization and second-eigenvalue tests at 128 frequencies. The finite optimal value supplies the lower endpoint and the all-frequency tail estimate bounds any further improvement. These tests do not establish infinite-frequency uniqueness. For the three-band calcium graphite model the lower endpoint comes from the projected assignment and the upper endpoint from the time-step comparison with a controlled tail. No unique optimizer is asserted there.

From this directory run `python -B scale.py` with NumPy. The checker rebuilds the nine models, verifies the enclosures and compares with the saved endpoints. Run `python -B test_scale.py` for the regression checks. See the [verification guide](../README.md) for the remaining checks.
