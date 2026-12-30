# Independent numerical validation of Paper 5

**The 270 panel–temperature pairs have a definite threshold classification in the reconstructed model.** At 196 pairs every compatible assignment has all-frequency score below one. At the other 74 pairs an explicit compatible assignment scores above one. The 196 exclusions include 32 for which even the simpler finite comparisons exceed one. They all occur below 300 K.

These are computed mathematical statements about the saved decimal inputs. The 270 pairs reuse the same nine reconstructed panels, including two drawings for one undoped composition. They do not constitute independent observations. The numerical argument is independent of the earlier solver. It uses the same spectral reconstructions, with no new physical measurements or electronic-structure calculations.

## What changed

The first calculation uses 128 positive frequencies per band and 2,048 time slices throughout. It independently reconstructs the inputs, encloses the required step integrals and matrix entries, and checks eigenvalue bounds using integer vectors. A new bound on the mixed block between retained and omitted frequencies improves the tail test. A feasible reassignment resolves the remaining case from the opposite side. No interpolation in temperature is used.

| Test on the same 270 pairs | Below one for every assignment | A feasible score above one | Unresolved |
|---|---:|---:|---:|
| Either simple baseline plus the original witness | 164 | 73 | 33 |
| Original time comparison and tail plus the original witness | 194 | 73 | 3 |
| Time comparison with the improved tail and one alternative witness | 196 | 74 | 0 |

The first two rows reproduce the classification implied by [the finer scan](../decisions/full.csv) with verified arithmetic. The third is a post hoc extension. An upper estimate above one can never on its own establish the second column of outcomes.

### The three formerly unresolved cases

| Panel and temperature | Original witness | Original time upper comparison | Revised result |
|---|---:|---:|---|
| Al20, 45 K | 0.994275 | 1.026184 | A feasible score at least 1.0116175962 |
| C12.5, 40 K | 0.966793 | 1.008028 | All assignments at most 0.9990289317 |
| CaC₆, 35 K | 0.974111 | 1.000048 | All assignments at most 0.9811998453 |

The first two numeric columns give nearest-decimal summaries. The last column uses outward-rounded endpoints. The [full records](certificates.csv) and [proof of the numerical bounds](proof.md) include the resolution, sign convention and mixed-block estimate. At Al20 the alternative uses DOS in the integer ratio 123 to 186. The pair total is 47547/2000 in these flow units. Fill every capacity below 58.75 meV, put the exact remaining mass at 58.75 meV and assign zero above it. The remaining mass is approximately 0.15069409 against a capacity of about 0.59321436. Both diagonal channels take the residuals.

## A separate optimality test

For a two-band finite section the low-energy and high-energy fills successively minimize and maximize every folded lag **entry**. That ordering alone does not give a quadratic form bound. [A weighted Laplacian inequality](optimal.md) supplies a comparison that agrees with the low-energy matrix on one selected vector. An integer residual proof locates the exact physical eigenvector in a narrow interval and bounds every other mode strictly below it. This certifies the low-energy fill as the unique maximizer on each tested finite, fixed-row grid.

The follow-up covers the 30 two-band cases among the 32 additional exclusions, plus Al20 at 45 K. Each is tested at the central input, 5% row tolerance and 10% row tolerance. All **93 two-band certificates** succeed after reducing the tolerance problem to fixed rows and reduced pair totals. The three-band cases use bounds and feasible witnesses only. No claim is made that the finite maximizing assignment also maximizes the infinite-frequency score.

| Central input | Certified finite maximum at 128 frequencies per band | Full supremum upper bound |
|---|---:|---:|
| Al20, 45 K | [1.0116175962, 1.0116175965] | 1.0117007305 |
| C12.5, 40 K | [0.9867826927, 0.9867826930] | 0.9868776579 |

The smaller C12.5 upper bound here replaces the relaxed time comparison by the exact finite optimum before adding the mixed-frequency estimate. The [99 follow-up records](optimal.csv) also enclose the high-energy fills and the auxiliary comparison matrices for both bands. Across the 93 two-band checks the certified lower bound on the exact band difference divided by the largest trial coordinate is at least 0.0000016129. The finite top exceeds the certified complement bound by at least 0.5140873453.

## Sensitivity of the additional exclusions

Keep DOS and support fixed. Independently allow each positive row entry to vary by the stated relative tolerance and require each interband total to remain at least the original total times one minus the tolerance. Zero entries stay zero. A positive physical eigenvector can be chosen decreasing in frequency after the stated congruence. This implies an exact reduction to rows at their upper endpoints with pair masses at the lower endpoints. The [proof](optimal.md) also shows why this argument needs the physical maximizing vector.

| Tolerance | Earlier entrywise rule below one | After whole-row reduction and time test | After finite optimality test | Explicit allowed witness above one |
|---|---:|---:|---:|---:|
| 0% | 32 | 32 | 32 | 0 |
| 5% | 20 | 23 | 23 | 9 |
| 10% | 8 | 14 | 15 | 17 |

The denominator is the 32 central cases where the improved time test adds an exclusion to both baselines. Each later column of exclusions retains earlier successful tests. The last column describes the other cases after all tests. The original retest used a different selection of 30 cases with 22 and 10 exclusions at 5% and 10% under the earlier rule. Both sets of counts are checked.

The final improvement arises at C10, 60 K, with the 10% allowance. Even before the tail, the whole-row time-step comparison is between 1.0011524621 and 1.0011524624. The certified physical finite maximum is between 0.9927783148 and 0.9927783151, giving a full ceiling of 0.9928393579. In three-band CaC₆ at 40 K, the whole-row time-step test alone gives a 10% full ceiling of 0.9905050263.

The tolerances have no confidence interpretation. They do not cover misplaced energies, missing peaks, errors in DOS, changes to the coupling mechanism or a repulsive term. An allowed witness above one demonstrates a possibility in the mathematical uncertainty set. It supplies no probability for a material or measured transition temperature.

## Inputs and conventions

[models.py](models.py) checks SHA-256 of the following three files with line endings normalized to LF. It reads their saved decimals as exact fractions. The chosen thermal constant is the printed 0.08617333262145 meV/K. All traces are separately normalized before symmetrizing the two directed DOS-weighted flows at each energy.

- [Boride profiles](../validation/profiles.csv) and [strengths](../validation/strengths.csv) use [De la Peña-Seaman et al., Figs. 1–3 and accompanying text](https://arxiv.org/pdf/1012.3330v1#page=8). The paper states the undoped couplings and DOS. The substituted strengths in this study are readings of plots. The same reverse-channel shape is used in both directions on the common 240-line grid.
- [CaC₆ drawing coordinates](../bound-materials/fig1.csv) use [Sanna et al., Fig. 1 and the top part of Table I](https://arxiv.org/pdf/1108.2800#page=4). The calculation linearly interpolates on the saved 200-point grid and retains the two capped peaks as described in [the input note](../bound-materials/fig1-note.md). The table caption puts the first index in columns. This reconstruction uses **displayed rows as incoming**. That choice follows the direction of the large 2-to-1 and 2-to-3 terms discussed in the text, the incoming panels of Fig. 1, the source DOS denominator in [Eq. (11)](https://arxiv.org/pdf/1108.2800#page=3), and approximate reciprocity. For instance, 0.412 × 0.136 is close to 0.104 × 0.546. The indexing ambiguity is an input limitation.

Only the offline input files and study outputs are shared with the earlier computation. No prior solver module is imported. The [first numerical proof](proof.md) and [second mathematical argument](optimal.md) describe dependencies on the analytic comparison and physical tail in [the manuscript](../../main.tex). There is no new formal proof audit or external peer review here.

## Offline replay

Run from this directory. The verified environment used Python 3.12.14 with NumPy 2.3.5 for trial vectors. The check itself uses arbitrary-precision integers and fractions. The score comparisons use no floating-point acceptance tolerance. A separate consistency audit compares the endpoints with the prior floating estimates. The generators set the linear algebra libraries to one thread.

```powershell
python -B -m unittest -v
python -B audit.py
python -B cone_check.py
python -B certify.py --focus
python -B optimal.py --focus
```

The tests include independent high-precision price checks, forced mass at capacity, signed comparisons, arbitrary trial directions, direct matrix assembly, the analytic infinite remainder, extreme fills, a zero-difference rejection, and archive classifications. The focused commands recompute five original decisions and three follow-up panel temperatures, respectively. For the complete numerical replay run

```powershell
python -B certify.py
python -B optimal.py
```

The first recomputes all 270 classifications from the three input files. Decision implications allow many expensive columns to be skipped. The second reads the selection and previously certified three-band bounds from the first archive and verifies 99 follow-up rows. To regenerate the two archives, add `--write` to each of the last two commands, in that order. The [audit](audit.py) also requires [the original selected retest](../decisions/refined.csv) and the finer scan. Without those prior floating outputs the two generation commands still work.

The archives give directed enclosures and validation summaries. The verifier regenerates trial vectors locally and checks that the new proof fits inside the saved endpoints. A different floating library can propose a looser vector and cause a check to fail without contradicting a prior certificate. The proofs rely on the stated analytic facts, program correctness and exact arithmetic of the runtime. They are separate from formal verification of the analytical comparison.
