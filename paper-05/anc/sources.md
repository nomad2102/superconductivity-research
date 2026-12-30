# Sources and limits of the revised comparison

The starting point is the archived numerical study. The decimal files for the independent checks are [profile samples](validation/profiles.csv), [band strengths](validation/strengths.csv) and [calcium graphite curve coordinates](bound-materials/fig1.csv). The [calcium graphite figure note](bound-materials/fig1-note.md) describes the clipping. The independent calculation uses the same rule for reading the figures. It then imposes reciprocity in the optimization model as stated in the paper.

## Two-band benchmark

Tables 1–4 use [Golubov et al., Fig. 1](https://arxiv.org/abs/cond-mat/0111262) and [Mitrović, Figs. 1 and 3](https://arxiv.org/abs/cond-mat/0402473). The [first trace](mgb2-two-gap/spectra.csv) is in inverse centimeters and the [second trace](mgb2-two-gap/alternate.csv) is in meV. The [model](mgb2-two-gap/model.py) converts the first energy axis to meV, clips negative ordinates and normalizes each channel to the couplings in [Nicol and Carbotte, Section IV](https://doi.org/10.1103/PhysRevB.71.054501). The two traces share an underlying calculation. Neither is an independent experimental observation.

## What is prior work

* The optimizer order for a single isotropic kernel is already in [Kiessling, Altshuler and Yuzbashyan, Proposition 8](https://doi.org/10.1007/s10955-025-03468-z) and [Rens, Lemma 12](https://arxiv.org/pdf/2611.20496#page=13). Rens discusses the limits of that setting on [page 18](https://arxiv.org/pdf/2611.20496#page=18). The order principle itself is not claimed here. The revised argument uses a bandwise cone, raises row entries by intraband additions and reduces the uncertain reciprocal totals to exact smaller totals.
* [Dolgov and Golubov](https://doi.org/10.1103/PhysRevB.77.214526) discuss the role of interband processes and low energies. [Mitrović](https://arxiv.org/abs/cond-mat/0402473) studies unequal channel sensitivities. The new question fixes the complete row spectra and pair integrals simultaneously. The sufficient test uses a positive band difference, a weighted quadratic comparison and a separate second-eigenvalue check to select a unique finite maximizer. It can fail on other data.
* A targeted literature search for multiband Eliashberg spectral redistribution, fixed row sums, ordered optimizing gap vectors and optimal interband allocations did not locate this particular combined test. This observation does not establish priority. The comparison joins familiar linear algebra and variational arguments. The original bibliography retains its neighboring scalar bounds and second-moment comparisons.

## Why the input is conditional

* [De la Peña-Seaman et al., Figs. 1–3](https://arxiv.org/pdf/1012.3330v1#page=6) give the substituted boride series. Where the interband shape is common we use it for both directions before imposing reciprocity. The two undoped panels are correlated.
* [Sanna et al., Fig. 1 and Table I](https://arxiv.org/pdf/1108.2800#page=4) supply the calcium graphite data. Their caption runs the first index along columns. The working model takes the displayed rows as incoming, supported by the approximate DOS-weighted equality 0.412 × 0.136 ≈ 0.104 × 0.546. We make the convention explicit and treat its choice as an input assumption.
* The [doped MoS₂ code](https://github.com/janberges/mos2ebmb/blob/main/tc.py#L31-L38) populates both intervalley entries with the same total curve in that comparison. The [Materials Cloud MgB₂ inventory](https://archive.materialscloud.org/records/a6p4k-eh221/preview/README.md?include_deleted=0) lists calculation inputs and scripts. Neither provides an independently tabulated set of all four measured or computed channel curves with the required normalization in the material reviewed here. No new blind raw spectrum test is claimed.

A clean external check should take channel-resolved positive spectral weights, a common energy grid and partial densities from the same calculation. Fix the normalization, withhold the allocation, and run both comparison tests on rows and totals. Only then reveal the original allocation and check its score against the reported upper limit.
