A finite certificate for the spectral-area bound in linearized Eliashberg theory
Ivan Chukhryaev

From this directory run the following checks with Python 3.11 or later.
No third-party Python packages, solver output or downloads are needed
for these four commands.

    python -B verify.py
    python -B independent.py
    python -B match.py
    python -B recount.py

verify.py checks the 254 intervals, outer bound, two trials and moment
bound in shift order. independent.py checks the same witnesses with a
different interpolation estimate, column summation and pi enclosure.
Both use exact integer or rational operations for the decisions.
witnesses.json contains rational node positions, positive integer row
weights, the two trial vectors and the moment weights. match.py compares
them to the Lean literals and replays the scaled integer inequalities.
It uses fixed pi endpoints for two final comparisons. The other verifiers
derive their pi bounds. Printed approximations are for display.

Formal verification

Install the Lean 4.12.0 toolchain and git, then from this directory run

    lake update
    lake exe cache get
    python -B check_area.py

Dependency setup uses the network and requires sufficient disk space for
Mathlib. The supplied Lake project pins Mathlib v4.12.0. check_area.py
rechecks 20 source modules in a fresh local directory under .lake. The
included area-axioms.txt records a Windows build with source hashes.
A successful run replaces this report with the local audit, which can
differ by platform. AreaTheorem.lean contains the universal statement,
AreaPhysical.lean the normalization, AreaCorollary.lean the conditional
tests, and AreaInteger.lean the scaled row checker. AreaData.lean and
AreaLower.lean contain four closed native_decide computations. The
numerical results rely on Lean.ofReduceBool and the compiled evaluator.
Neither a floating-point eigensolver nor the Python replay is a premise
of the Lean proof. Verify the supplied SHA256SUMS before regenerating
any files, including the axiom report.

Recounting the empirical comparisons

caps.json contains derived rational bounds, not the source spectra.
Each entry is [source, identifier, mode, [[area, moment], ...]].
A null area means no finite upper bound was given. All numbers are
strings representing rational numbers. Units are K for area and K^2
for the second moment. Modes for the 369 computed spectra are

    full    ten visible groups
    R       high two hidden with a moment limit only
    floor   R plus the lower energy
    WH      hidden mass and maximum energy
    ends    first and last groups hidden with a common moment limit

For the five reserved families the visible groups are 2 through 9.
R uses a rounded-up actual hidden second moment, R_ell adds the
minimum energy and W_H uses the combined mass and maximum energy.
recount.py applies the rules to the derived inputs, tests the table
and figure values, and checks the effects of rounding. These inputs
cannot verify source selection, upstream calculations or the accuracy
of the physical model. See the manuscript for the construction.

Sources for the empirical inputs
JARVIS-SuperconDB 3D file 38307921
https://doi.org/10.6084/m9.figshare.21370572
Materials Cloud 2025.175 version 4, BaB2 sensitivity and EPW screening
https://archive.materialscloud.org/records/0kqen-w8h90
The source publications and dataset credits are in the manuscript.
