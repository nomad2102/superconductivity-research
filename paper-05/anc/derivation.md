# A comparison for incomplete two-band spectra

These are working notes for the [pilot](protocol.md). The folded form and positivity argument build on [Siraj, Theorem 6 and supplement](https://doi.org/10.5281/zenodo.24234156). The calculation is finite. Energies are in meV.

## Given information

Take the first $N$ positive Matsubara frequencies on each band with even frequency symmetry and zero Coulomb term. The nonnegative coupling weights integrate $2\alpha^2F(E)\,dE/E$. Write $r=N_\sigma/N_\pi=155/213$ for the ratio of density weights. In energy bin $b$ the row totals $a_b,d_b$ and line energy $e_b>0$ are known. Every reciprocal completion has

$$
\Lambda_b=\begin{pmatrix}a_b-x_b&x_b\\rx_b&d_b-rx_b\end{pmatrix},
\qquad 0\le x_b\le m_b=\min(a_b,d_b/r),
\qquad \sum_b x_b=X.
$$

Here $X=0.213$. Only its distribution is hidden. This keeps the mass correction fixed, unlike deleting both interband spectra outright.

## Finite operator

Let $p_n=2n+1$ and $c_b(k)=e_b^2/(e_b^2+(2\pi k_BT k)^2)$. Define the pairing matrix and diagonal mass correction, retaining zero transfer in each,

$$
(L_b)_{nm}=\frac{c_b(|n-m|)+c_b(n+m+1)}{\sqrt{p_np_m}},
\qquad (H_b)_{nn}=\frac{c_b(0)+2\sum_{j=1}^{n}c_b(j)}{p_n}.
$$

The latter uses the full normal sum before truncation. Summing $c_b(|n-m|)-c_b(n+m+1)$ over $m\ge0$ cancels the common tails and gives its numerator. Write $F_b=L_b-H_b$. Symmetrize the gap variables by $\sqrt{N_i/p_n}$ on band $i$. Expansion gives

$$
K(x)=K_0-qq^\top\otimes P(x),\quad
K_0=\operatorname{diag}\left(\sum a_bF_b,\sum d_bF_b\right),\quad
q=(1,-\sqrt r)^\top,\quad P(x)=\sum x_bL_b.
$$

The subtraction removes the reassigned intraband pairing and adds the symmetric off-diagonal terms. Write $\kappa$ for the largest algebraic eigenvalue. Moving the normal correction to the right sets the instability threshold to 1. A value below 1 in this section does not exclude a larger value in an enlarged section.

## Lower bound on the penalty

Put $z_b=e_b/(2k_BT)$, $0\le s\le1$ and $g_b(s)=z_b\cosh(z_bs)/\sinh z_b$. Integration gives

$$
c_b(k)=\int_0^1g_b(s)\cos(\pi k(1-s))\,ds.
$$

With $\phi_n(s)=\sqrt{2/p_n}\cos(\pi(n+1/2)(1-s))$, the cosine product identity gives $L_b=\int_0^1g_b(s)\phi(s)\phi(s)^\top\,ds$. Each $L_b$ is positive semidefinite. Set

$$
h(s)=\min_{0\le x\le m,\ \sum x_b=X}\sum_b x_bg_b(s),\quad
P_*=\int_0^1 h(s)\phi(s)\phi(s)^\top\,ds.
$$

At each $s$ fill bins in increasing order of cost $g_b(s)$ until the mass $X$ is used. Moving mass from any more expensive bin to a cheaper available one proves optimality. The choice may vary with $s$. For any one physical allocation, $P(x)-P_*$ is the integral of a nonnegative scalar times a positive semidefinite outer product. Thus $P(x)\succeq P_*$. We do not assume that $h$ itself comes from a physical allocation.

Each $g_b$ increases with $s$, so $h(s)\ge h(0)$. Orthogonality of the half-integer cosines yields $P_*\succeq h(0)\operatorname{diag}(1/p_n)$. Substitution gives

$$
V=\max_x\kappa(K(x))\le U=\kappa(K_0-qq^\top\otimes P_*)
\le S=\kappa(K_0-qq^\top\otimes h(0)\operatorname{diag}(1/p_n))
\le D=\kappa(K_0).
$$

D discards the constraint on interband mixing. V and U agree when the allocation is forced.

## Evaluation and prior-art baseline

For $z_j>z_i$ the ratio $g_j/g_i$ increases strictly for $s>0$ because $z\tanh(zs)$ increases with $z$. The ratio starts below 1 and ends above 1 by monotonicity of $z/\sinh z$ and $z\coth z$. Each pair exchanges order once. The code bisects these crossings and integrates the selected combination on each interval. For $t=\pi k$ the primitive from 0 is

$$
\int_0^s g_b(v)\cos(\pi k(1-v))\,dv
=\frac{(-1)^k z_b}{\sinh z_b}
\frac{z_b\sinh(z_bs)\cos(ts)+t\cosh(z_bs)\sin(ts)}{z_b^2+t^2}.
$$

This avoids vertex enumeration for U. For a separate benchmark, $\kappa(K(x))$ is a supremum of affine functions of $x$ over unit vectors. A convex function on this polytope reaches its maximum at a vertex. Two coordinates strictly between bounds allow a small mass transfer in either direction, so at a vertex at most one bin is fractional.

A second comparison follows [Siraj, Corollary 1](https://doi.org/10.5281/zenodo.24234156). Rewrite $K$ using $F_b$ for all pair terms including off-diagonals, with residual $-qq^\top\otimes\sum x_bH_b\preceq0$. Apply the spectral norm to each block, using the lengths of the two band components as weights. This gives the comparison matrix

$$
B(x)=\begin{pmatrix}
\|\sum(a_b-x_b)F_b\|&\sqrt r\|\sum x_bF_b\|\\
\sqrt r\|\sum x_bF_b\|&\|\sum(d_b-rx_b)F_b\|
\end{pmatrix}.
$$

Its top eigenvalue is a supremum over nonnegative unit vectors because the entries are nonnegative. The resulting weighted sums of norms are convex in $x$, so the largest comparison B also occurs at a vertex. The pilot uses full finite spectral norms, without assuming equality with the largest algebraic eigenvalue in each block.
