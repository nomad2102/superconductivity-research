# Reproducing the multiband pairing bounds

The checks start from captured spectra, figure coordinates and decimal strengths. They run offline with Python and NumPy. They do not require a crystal solver, external research PDFs or a plot extraction environment.

## Run the numerical checks

From the directory containing [main.tex](../main.tex), use Python 3.12 with NumPy. The tested versions were Python 3.12.14 and NumPy 2.3.5. Leave assertions enabled and preserve file bytes, including line endings.

~~~text
python -B anc/replay.py --quick
python -B anc/replay.py
~~~

The first command checks [file hashes](SHA256SUMS), the saved proof audits, the six table bodies, threshold counts, the 45 K example and regression tests. It compares the stored values and runs small calculations. The second repeats those checks, reruns all numerical programs and verifies that the inputs and records remain unchanged. It sets the linear algebra libraries to one thread. The complete run can take several minutes.

The [manifest](SHA256SUMS) uses paths relative to the manuscript directory. It covers the seven TeX files and all supporting files except the manifest itself. The [Lean rebuild](formal/README.md) is separate. The numerical replay reads the theorem sources and dependency reports without invoking Lean.

## Find the calculation behind each table

| Paper | Calculation | Outputs |
| --- | --- | --- |
| Table 1 | [Enumerate feasible vertices](pilot.py) for two reconstructions of MgB₂. The primary comparison generates 76 vertices. The archive records an attaining allocation. | [Scores](scores.csv) · [Allocations](allocations.csv) |
| Tables 2–3 | [Retain the original energy grid](followup.py) and [count shared support points](tables.py). | [Bounds by bin width](followup.csv) · [Support rows](../support-rows.tex) |
| Table 4 | [Bound the omitted frequencies](tail.py) on the two original reconstructions. | [Tail estimates](tail.csv) |
| Table 5 and Section 5.4 | [Compare nine panels](validation/compare.py) and [vary row strengths](validation/stress.py). | [Calibration](validation/calibration.csv) · [Scores](validation/scores.csv) · [Sensitivity](validation/stress.csv) |
| Table 6 | [Scan the grid](decisions/decisions.py) and [repeat at higher resolution](decisions/full_scan.py). | [Coarse grid](decisions/scan.csv) · [Retest](decisions/refined.csv) · [Full grid](decisions/full.csv) |
| Table 7 | [Enclose the scores](independent/certify.py) and [verify the 45 K reversal](separation.py) with exact rational comparisons. | [270 classifications](independent/certificates.csv) · [Proof](independent/proof.md) |
| Table 8 | [Check uncertainty and optimality](independent/optimal.py) and [test the C10 exception](independent/cone_check.py). | [99 records](independent/optimal.csv) · [Proof](independent/optimal.md) |
| Section 7.4 | [Recompute all nine 300 K comparisons](room-temperature/scale.py). | [Directed intervals](room-temperature/scale.csv) · [Interpretation](room-temperature/README.md) |

The 99 records include 93 two-band tests and six three-band comparisons. Table 8 counts only the 32 additional exclusions at each tolerance, leaving out the Al20 reassignment. The [numerical guide](independent/README.md) explains why the earlier 30-case sensitivity test and this later 32-case test differ.

## Inputs and assumptions

- The [first trace](mgb2-two-gap/spectra.csv) and [second trace](mgb2-two-gap/alternate.csv) describe two renderings of one calculation. The [normalization code](mgb2-two-gap/model.py) supplies the four channels used in the [pilot protocol](protocol.md). The [finite comparison](derivation.md), [within-bin correction](followup.md) and [tail estimate](tail.md) give details behind Tables 1–4.
- The nine-panel series uses the [boride profiles](validation/profiles.csv), [coupling strengths](validation/strengths.csv) and [calcium graphite coordinates](bound-materials/fig1.csv). The [source notes](sources.md) record how the data were interpreted. The [figure note](bound-materials/fig1-note.md) records the original clipping and indexing choices. Both implementations subsequently enforce reciprocity.
- The exploratory calculations compare floating-point values with absolute tolerance 10⁻¹⁰. For Sections 6–7 the separate implementation uses NumPy to propose vectors and integer or rational arithmetic to check the bounds. Other linear algebra libraries may propose vectors that yield looser bounds. The numerical proof assumes the mathematical comparisons and the correctness of the programs.

## Distribution

Section 8 describes the local archives used during internal review. The current packages share the seven final TeX files at the top level and these supporting files. The repository package also includes the reviewed PDF and a paper overview. The table generator checks the distributed TeX files directly. There is no need for an earlier draft, the review workflow or a parent project checkout.
