# Extending the comparison beyond a finite section

Exploratory extension, 28 December 2026, after the [finite pilot](protocol.md) and [within-bin correction](followup.md). Retain the two original row measures, finite mass and second moment, reciprocity at each energy, nonnegative interactions, the even sector, 300 K and zero Coulomb term. Only the allocation to the cross channel can change, while its integrated σπ weight stays fixed at X = 0.213. The relaxed distributions within bins are a comparison device for the head only. The full operator always uses the original fixed row measures. For each of the two reconstructions, use 1 meV uncertainty bins and 16, 32 and 64 positive frequencies per band in the head. Compare the resulting upper estimates to a known feasible lower value on twice as many frequencies. This is a pencil-and-paper inequality with a floating-point demonstration. The later [Lean development](formal/README.md) covers parts of the analytic argument. The table in this note uses floating point.

## Comparison

Use the symmetric operator $K$ in the [derivation](derivation.md), now on both bands and all nonnegative frequency indices. Put $p_n=2n+1$. Let $R_i(k)$ be the sum of the transfer coefficients to all destination bands for band $i$ at lag $k$, and set

$$
C=\max_i \int \left(\frac{E}{2\pi k_BT}\right)^2 \,d\lambda_i(E).
$$

Then $0\le R_i(k)\le C/k^2$ for $k>0$. With density weights $N_i$, take positive test weights $w_{in}=\sqrt{N_i p_n}$. After multiplication by $w_{jm}/w_{in}$, the sum of the positive pairing entries over destination bands $j$ at index $m$ is

$$
\frac{R_i(|n-m|)+R_i(n+m+1)}{p_n}.
$$

Summing over $m\ge0$ counts transfer zero once and every positive lag twice in the numerator. Subtract the diagonal mass term, which removes zero and twice the lags through $n$. This gives the **full** weighted row sum $2\sum_{k>n}R_i(k)/p_n$. All off-diagonal entries are nonnegative. Restricting to rows and columns with $n,m\ge N$ only lowers that sum. Hence the tail's top quadratic value is at most

$$
d=\frac{2C}{N(2N+1)}.
$$

This bound holds for every finite test vector supported in the tail. Apply $2u_i u_j\le u_i^2 w_j/w_i + u_j^2 w_i/w_j$ to each off-diagonal pair and leave the diagonal intact. The same argument bounds the top on every finite support. The pairing part alone has uniformly bounded positive weighted row sums, and the subtracted diagonal is bounded. Thus the symmetric operator is bounded and the estimates extend by density. The weight vector itself need not be square summable.

## Coupling of the two sections

For $r\ge1$, set $S(r)=1/r^2+1/r$, an integral upper estimate of $\sum_{k=r}^\infty k^{-2}$. For $n<N$ the cross terms have lag sequences starting at $N-n$ and $N+n+1$. For $n\ge N$ and $m<N$ they use the disjoint intervals $[n-N+1,n]$ and $[n+1,n+N]$. Thus the maximum weighted row sums from head to tail and back are bounded respectively by

$$
a=C\max_{0\le n<N}\frac{S(N-n)+S(N+n+1)}{2n+1},
\qquad b=\frac{2C}{2N+1}.
$$

For the rectangular nonnegative cross block $B$, weighted Cauchy–Schwarz gives $\left|x^\top B y\right|\le\sqrt{ab}\,\|x\|\|y\|$. Specifically, insert the two reciprocal square roots of the weight ratio into each summand, split $B_{ij}$ equally between the two factors, and use the two row bounds on the resulting sums.

If $U$ bounds the head for **all** admissible allocations then a two-dimensional comparison of head and tail norms gives

$$
\sup_\lambda \sup_{\|x\|=1}\langle x,K(\lambda)x\rangle
\le \frac{U+d+\sqrt{(U-d)^2+4ab}}2.
$$

The head uses the original unbinned mass and row transfers. Its $U$ follows from the within-bin estimate. The lower witness is the original feasible allocation restricted to twice the head size, embedded by zeros. Finite row data, independently uncertain diagonal terms, a nonreciprocal interaction, or a Coulomb term would require a different justification. In particular, determining the tails does not resolve uncertainty in the reconstructed input spectra.

## Reproduce

Run `python -B tail.py` and `python -B -m unittest -v test_tail` from this directory. The [computed table](tail.csv) reports upper estimates and feasible lower witnesses. A finite-section numerical check tests all three block inequalities on the original allocation. The argument above is uniform in allocations and does not rely on the examples. The block comparison and weighted row inequalities are standard methods, not a separate claim of priority.
