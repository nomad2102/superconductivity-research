Reproducing the midpoint-pair study
Ivan Chukhryaev

Use Python 3.12 with NumPy. Calculations were checked with Python 3.12.14
and NumPy 2.3.5. Run in this directory with assertions enabled.

    python -B verify.py

This works offline. It runs the enumeration checks, all unit tests,
regenerates the integer interval certificates, repeats the two fixed-seed
sampling experiments and recomputes the figure coordinates in a temporary
copy. It requires exact agreement of the printed certificates and checks
the sample summaries and curve values with numerical tolerances.
Pseudorandom streams and low-order floating-point digits can vary across
NumPy versions. No thermodynamic limit is taken.

For the additional check on the archived bilayer data, obtain the original
ZIP from https://doi.org/10.5281/zenodo.15921003 (Zhang et al., 2025).
Keep it unmodified and pass its path as the only argument to verify.py.
The ZIP is external to this distribution. The expected SHA-256 is

b334ccbcb80ee405946d8275da335e19404fa38f4a9f9c4ae691738753881025

    python -B archive.py path/to/plotting-data.zip

The archive script reads the sheet-1 time and response means. It tests
conditional identities between those means and makes no assumption about
what an individual Monte Carlo history looked like.

Files
  tilt.py sums all discrete fields on three graphs, including a signed
  triangle. It also checks the Gaussian projection for fixed residual fields.

  bilayer-hopping/hopping.py supplies common directed integer operations
  and dimer and square enclosures. Certificates marked matched use density
  close to 0.75. The other rows and the four sample_dimer.py controls
  provide further examples and are outside the six-row simultaneous
  confidence statement of the article. All exact claims in the paper are
  for the specified transfer order and time step.

  bilayer-chain/certify.py uses the same integer library to bound the
  midpoint, half moment, affinity, sector energies, spectral margins and
  necessary sample counts. For each of the six settings, *_lo and *_hi
  are outward bounds. The sampling ratio uses the ordinary denominator
  and the common spin convention described in the paper.

  bilayer-chain/sample.py runs the six direct and joint experiments.
  Each uses the potential stored to six decimals. The table uses unit
  sector weight. The balanced extension is tested separately. The seed, draw
  count, rejections, bounded means and intervals are in samples.csv.
  test_chain.py also checks the balanced version and independent
  calculations with a spin-interleaved site basis.

  bilayer-contact/contact.py encloses the chemical potential of the exact
  two-rung sector crossing, a matrix element and the two tilted rates.
  Its input parameters are defined in the script. The separate test
  sums the discrete fields explicitly and checks the spectra in a second
  occupation ordering. Keep the three sibling directories together.

  bilayer-chain/curve.py computes curve.csv at the tabulated four-site
  potentials. The nonnegative base-10 logarithm in the final panel
  uses max(1, P/(8*upper^2)). Only the specific points in certificates.csv
  have integer enclosures. Plot interpolations are illustrative.

The programs ending in .py contain their parameters. Direct execution of
the certificate, sampling and curve generators rewrites their CSVs.
The top-level verifier runs these programs in a temporary copy.
