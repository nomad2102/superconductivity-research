# Bounding multiband Eliashberg pairing with incomplete interband spectra

**Ivan Chukhryaev**  
Independent Researcher · [ORCID 0000-0002-9645-591X](https://orcid.org/0000-0002-9645-591X)

[Read the paper](paper.pdf) · [LaTeX](main.tex) · [Run the checks](anc/README.md) · [Lean proofs](anc/formal/README.md) · [Input sources](anc/sources.md)

Suppose we know how strongly each band of electrons couples to vibrations at every energy. For interactions between two bands, we know only the total coupling. Can we still tell whether the normal state is unstable to pairing?

**At 45 K the missing information can change the answer.** In a reconstruction of magnesium diboride with 20% aluminum substitution, the original assignment scores below 0.994361. Moving the same interband mass to the lowest available energies raises the score above 1.011617. Both assignments have identical row spectra and pair totals. The threshold is one, and these bounds include all frequencies.

## What the comparisons show

| Question | Result | Evidence |
| --- | --- | --- |
| How often can we decide? | Of 270 panel–temperature pairs, 196 stay below one for every allowed assignment. For the other 74, an explicit assignment exceeds one. The two baseline tests each excluded 164. | [Decisions](anc/independent/certificates.csv) · [Arithmetic](anc/independent/proof.md) |
| When does filling the lowest energies first work? | It gives the unique maximum in 93 selected two-band problems at 128 frequencies per band. The test uses 31 panel–temperature pairs and three tolerances, with fixed rows and pair totals after reduction. | [Test and proof](anc/independent/optimal.md) · [Records](anc/independent/optimal.csv) |
| How much can reassignment help at 300 K? | On every one of the nine panels, the gain is below 0.667% and the best score is below 0.132052. | [300 K analysis](anc/room-temperature/README.md) · [Intervals](anc/room-temperature/scale.csv) |

The percentage refers to the score after subtracting the normal mass correction in Section 2. Dividing by the renormalization factor preserves the threshold and can change the percentage. The finite uniqueness test makes no claim about uniqueness across infinitely many frequencies.

The nine panels represent eight compositions. Two plots depict the same undoped calculation. The conclusions assume the saved decimal reconstructions, even frequency symmetry and zero Coulomb repulsion. They give no experimental transition temperature or evidence of room-temperature superconductivity.

## Reproduce the results

From this directory, run the quick checks with Python 3.12 and NumPy. The second command repeats the full numerical study offline.

~~~text
python -B anc/replay.py --quick
python -B anc/replay.py
~~~

The [verification guide](anc/README.md) maps each table to its inputs and programs. The [Lean guide](anc/formal/README.md) explains how to rebuild 68 declarations in the first module and six in the second. Lean covers selected analytical inequalities. The full operator construction, numerical certificates and source reconstructions require separate arguments or checks.

To build the manuscript, keep all seven TeX files together and run `tectonic main.tex`. The output is `main.pdf`. The supplied reading copy is `paper.pdf`. Section 8 refers to earlier local review archives. This distribution puts the final manuscript sources here and the reproducible calculations in [anc](anc/README.md). The manuscript describes the use of generative AI and internal review.
