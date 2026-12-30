# Calcium graphite input decision

The original extraction note below covers the initial reading of the figure. Paper 5 uses the reconstructed curves. The [comparison code](../validation/compare.py) and [independent reconstruction](../independent/models.py) subsequently project the two directed flows onto their mean at each energy. The fallback models in the original protocol were for a separate study.

## Original note

Two of the nine vector curves in CaC₆ Fig. 1 are clipped by the upper edge (green in panels 1 and 2). The paper does not expose those peak heights. Retain the visible curves as an approximate shape reconstruction and also run every fallback Einstein model in the protocol. Interpolate between the clipped endpoints horizontally at the panel ceiling, without extrapolating a peak. Use the unbroken 200-point x coordinates, linear interpolation and the displayed 0 and 0.4 ticks to obtain nonnegative heights. Normalize every integrated spectrum to the corresponding entry in Table I. Report the differences before normalization. This is a band-resolved model with estimated shapes. It is not a full momentum-resolved dataset or a replication of the paper's temperature calculation.

Use the table as displayed, rows for the starting state and columns for the destination. For example, 0.412 × 0.136 is close to 0.104 × 0.546. Check all pairs by comparing DOS-weighted couplings with their transpose, and retain the reported small differences rather than imposing symmetry. Use the published DOS values in their printed proportions.
