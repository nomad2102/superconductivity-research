Reproducing the MgB2 integration-width study
Ivan Chukhryaev

Offline replay
--------------
Use Python 3.12 with the standard library. From this directory run

    python -B analysis.py

The analysis checks stored outputs, verifies the two local forecast
digests, reconstructs all 14 primary geometry triples, checks the extra
precision series and compares 24 predictions with the supplied tables.
The --record option rewrites the CSV result files. The reader need not
run any electronic solver. The calculations were tested with Python 3.12.14.

Data
----
bands.json stores ordered lists of the negative displacement, center and
positive displacement keyed by mesh size and hundredths of a Ry.
For example, 12-1 denotes 12 cubed with 0.01 Ry smearing. Each object
contains the original XML digest, Cartesian atomic coordinates
in bohr, forces in Hartree/bohr, stress in Hartree/bohr^3, energy and smearing
correction M in Hartree, and the Fermi energy mu and width s in Hartree.
The lines records are tuples of integer reciprocal indices modulo n,
star multiplicity before spin and the 12 eigenvalues in Hartree. Spin
degeneracy is applied once when forming weights. The displacement along
Cartesian y moves atom 2 in the positive direction and atom 3 in the
negative direction for the positive geometry.

precision.json has the same schema for the second pair of 16-cubed
triples, obtained by changing only the electronic stopping threshold.
The two files ending in -forecast.json are the original local prediction
records, including parameters, source digests and the forecasts for the
displaced geometries. Project-relative filenames inside them describe
the original research environment. They are not dependencies of the replay.
chronology.csv associates each of the 12 prospective electronic calculations
with its prior prediction and the hashes of its deck and output XML.
The six precision checks have no prediction record. All times refer to
the same machine with an explicit UTC offset. No external timestamp is
asserted. Predictions first appeared after the original 20 comparisons
had been examined.

modes.csv lists the force, energy, quartic-canceled and internal-energy
estimates in cm^-1. K_MP_Ha is the smearing correction curvature in
Hartree/bohr^2. contrasts.csv gives changes for one adjacent mesh or width
step at a time. comparisons.csv uses dense and coarse for source and
target, including on the same mesh. dK columns use Hartree/bohr^2.
The energy residual in microelectronvolts per cell is the average of
the two displaced residuals less the central one. forecasts.csv reports
both stored band predictions and the unchanged-source baseline.
precision.csv shows the effect of the tighter threshold separately.
Its nominal and XML columns perturb each energy independently by the
requested tolerance or by the final reported SCF error, respectively.
These are sensitivity scenarios. Neither scale is a rigorous energy
error bar. Figure 1 uses modes.csv and forecasts.csv.

External electronic calculations
--------------------------------
Quantum ESPRESSO PWSCF 7.5, single process and thread. The recorded build
reports commit 770a0b2d12928a67048e2f3da8d10d057e52179e-dirty.
We used the Windows binary distributed by QMatSuite at
https://github.com/QMatSuite/quantum-espresso-windows-exe/releases/tag/qe-7.5-win-oneapi-msmpi
The source changes behind the reported suffix are unknown. The digest
below identifies the executable used for the calculations. Rebuilding
from the recorded commit alone may give a different binary.

Binary SHA-256
287ea5f329fd31d68f55516747ee6d67e5fdab7d05eb67403538944c54df0107

Use the PseudoDojo scalar-relativistic PBE standard files from the EPW
tutorial, https://docs.epw-code.org/tutorials/tutorial_04/index.html
Uncompressed SHA-256
Mg.upf  15cdd9380687a47a1f4bc4ab5fe1f0c6d9c50891350fd8534c8f292b3ce0be14
B.upf   0684ccd9b6b3fded340d7b690c90745f075018366eb4e6c876736eb56111f799

The y0.in, ym.in and yp.in templates correspond to the 16 cubed, 0.02 Ry
source. For another grid replace the first three integers on the final
line, leaving the shifts at zero. Change degauss in Ry to the desired
width. The inputs directory contains the exact new decks. Run each in
a separate empty working directory containing both UPF files with

    pw.x -in scf.in

where scf.in is the selected deck. Retrieve mgb2.save/data-file-schema.xml.
The threshold is 1e-9 Ry for primary calculations or 1e-11 Ry for tighter
checks. Default starting wavefunctions include a randomized component.
Independent builds can vary in their last digits. The binary, primary
XML files and third-party pseudopotentials are outside the ancillary files.

Numerical limitations
---------------------
The study compares electronic integration strategies at a fixed geometry
and displacement. First-order MP uses a local charge root. The branch
checks use floating-point arithmetic. At 12 cubed there were transient
eigenvalue warnings during iteration 4 for minus at 0.03 Ry and plus at
0.02 and 0.01 Ry in the primary data. All three runs subsequently
converged. A timed-out earlier 12 cubed job was rerun from scratch.
A small forecast residual says nothing by itself about the limit of
vanishing displacement, the physical phonon or a critical temperature.
