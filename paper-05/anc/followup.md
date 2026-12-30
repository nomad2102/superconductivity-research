# Exploratory check after seeing the binning error

The original unbinned score exceeded the pilot's 15 meV point-mass bound. That bound used a different input. This separate check asks whether one can retain the original row transfers and only bin the uncertainty in the cross channel. Plan recorded after the main results and before running this check. Keep the Golubov and Mitrović inputs at 16 positive frequencies and consider widths 15, 10, 5 and 1 meV.

Use the exact quadrature row transfers of the two source reconstructions in the block-diagonal part. Use only the row totals per bin and integrated interband coupling for the cross-channel penalty. Let E be the actual energy of a line in a bin of width w and e its midpoint. Write z = E/(2 k_B T) and g(z,s) = z cosh(zs)/sinh z. Then

    ∂ log g / ∂z = 1/z − coth z + s tanh(zs).

For z > 0, 0 < coth z − 1/z < 1. The first inequality follows from tanh z < z. The second follows from exp(2z) − 1 > 2z. Also 0 ≤ s tanh(zs) ≤ 1 on 0 ≤ s ≤ 1. Thus the logarithmic derivative has magnitude at most 1. Throughout the bin,

    g(E/(2 k_B T),s) ≥ exp(−w/(4 k_B T)) g(e/(2 k_B T),s).

For each allowed interband distribution, its mass in a bin cannot exceed either row capacity after the density conversion. Consequently the same positive multiplier times the midpoint lower envelope is a valid lower symbol for the cross-channel penalty. This changes only that penalty, leaving the diagonal row operators at their original unbinned values. It permits continuous energy choices within each bin, throwing away the detailed shape constraints inside the bins.

Check that the original interband penalty dominates this relaxed penalty in positive semidefinite order and the resulting upper estimate lies between the known original score and the bound without a penalty, to tolerance 10⁻¹⁰. No vertex optimum is claimed for this variant. Treat the known original score as a feasible lower witness for the best possible score. This only handles uncertainty in the interband allocation conditional on the row data. This calculation leaves both row-data errors and the omitted frequency tail open. The [later tail estimate](tail.md) addresses the second issue.
