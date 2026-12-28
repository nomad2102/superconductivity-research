# Finite panel and witness replay

All reported decisions can be checked offline with Python 3.12 and NumPy. In this folder run

```
python -B numerical.py
python -B verify_panel.py
python -B existence.py --extra
```

The first command recomputes the four comparison columns and residuals of both numerical solutions using the packed input arrays. The second uses integer arithmetic to check every signed and weighted exclusion and all 100 complementary nonzero solutions. The third covers the extra boundary check at 128 frequencies. The latter has no positive coefficient-error allowance. The integer replays use arbitrary-precision integers and may need several minutes.

- [Input identifiers and hashes](inputs.json), [frozen protocol](protocol.md), [figure decision](fig1-note.md), [forecast](forecasts.json) and [original run record](run.json) describe the local prediction and solve sequence. The historical protocol retains its original hash. Its reference to a previous grid study gives background only.
- [Stored coefficients](coefficients.npz) are the exact inputs to the finite panel. The keys encode the label, temperature and number of positive frequencies. Each array contains 2N nonnegative lag blocks followed by one repulsion block, all in units of 10⁻¹². The panel uses all 15 models and both truncations. The grain of the table is one model, one temperature and one truncation.
- [Exclusion checks](robust.md) use [triangular witnesses](congruences.npz). [Existence checks](existence.md) use [integer centers and matrices](existence.npz). Numerical solution files contain band-major arrays whereas the certificates are frequency-major. The verifiers explicitly use the order for each file.
- [Full results](results.csv), [summary](summary.csv) and [sensitivity follow-up](sensitivity.csv) describe the observations. Additional cutoff cases used for sensitivity have a different sampling protocol and are outside the original 210. The nonzero certificate for AlV3 at 2 K and 128 frequencies is in [its own table](existence-extra.csv).
- [Numerical methods](../mgb2-bound-novelty) are the unchanged comparison routines for the panel. The solver and coefficient construction scripts document the original procedure. No external service is used by the replay.

## Provenance and optional reconstruction

The eleven single-band spectra are identified by their original hashes and calculation identifiers in [inputs.json](inputs.json). They come from the [Bercx et al. archive](https://archive.materialscloud.org/records/0kqen-w8h90). The three-band CaC₆ kernels are derived from [Sanna et al.](https://arxiv.org/abs/1108.2800), Fig. 1 and Table I. The corresponding strengths, raw integrals and normalization factors are recorded in the input metadata. Original papers, figure artwork and source archive members are not redistributed. The ancillary data start with the derived numerical coefficients.

The optional original-input scripts require additional files. Work in a separate copy. Supply the eleven original spectral files as materials/epw/FORMULA.a2f under the directory containing anc. Construct materials/epw_runs.csv with one row per archived material from the eleven single-band entries in inputs.json, excluding the added fields lambda_recomputed, lambda_printed and spacing_meV. Running extract.py retrieves the hash-checked original manuscript and uses pdfplumber to extract numerical points. Run sources.py, forecast.py and solve.py with generated output files absent to repeat the original process. A new run has new timestamps and may differ in its final digits or hashes. Preserve the original archive. None of these steps is needed for the finite verification.
