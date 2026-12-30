# Numerical certificate and mixed-frequency estimate

This note supplements [the manuscript](../../main.tex). It uses the same even-frequency, zero-repulsion model and the same normal subtraction. The only new operator estimate needed to resolve the two upper-bound cases is in Section 1. Sections 2–5 describe the numerical proof. All bounds apply to fixed decimal reconstructions or to the explicitly specified row perturbations.

## 1. A different bound on the mixed block

Write $p_i=2i+1$ with $i,j$ now **frequency** indices, and $a,b$ band indices. Let

$$
 R_*=\max_a R_a(0),\quad
 C=\max_a\sum_\ell {r_{\ell a}\over d_a}
              \left({E_\ell\over 2\pi k_BT}\right)^2,\qquad
 f(k)=\min(R_*,C/k^2),\quad k\ge1.
$$

Both $R_*$ and $C$ are uniform over allowed assignments. Let $B$ be the block of the **physical** operator taking $j\ge N$ into $i<N$. At fixed $(i,j)$, the band block $B_{ij}$ is symmetric by reciprocity and entrywise nonnegative. The weighted row sum at band $a$ with weights $\sqrt{d_b}$ equals

$$
 {R_a(j-i)+R_a(i+j+1)\over \sqrt{p_i p_j}}
 \le q_{ij}:={f(j-i)+f(i+j+1)\over\sqrt{p_i p_j}} .
$$

The diagonal similarity by the positive weights bounds the spectral radius by $q_{ij}$. Symmetry gives $\|B_{ij}\|_2\le q_{ij}$ even if some band eigenvalues are negative. For finitely supported $v$, apply the triangle inequality to each group of output bands, then Cauchy–Schwarz,

$$
 \|Bv\|^2\le\sum_{i<N}\left(\sum_{j\ge N}q_{ij}\|v_j\|\right)^2
 \le\left(\sum_{i<N}\sum_{j\ge N}q_{ij}^2\right)\|v\|^2.
$$

This argument uses a scalar matrix of **band-block norms**. It introduces no factor counting the bands. For $j\ge2N$, $q_{ij}^2\le4C^2/[p_i(4N+1)(j-i)^4]$. Summing the first inverse fourth power and integrating the remaining decreasing series gives

$$
 \|B\|^2\le L_N :=
 \sum_{0\le i<N}\sum_{j=N}^{2N-1} q_{ij}^2
 +{4C^2\over 4N+1}\sum_{i=0}^{N-1}
 {1\over p_i}\left({1\over(2N-i)^4}+{1\over3(2N-i)^3}\right).
$$

The finite bound extends by density. This estimate uses only row information and applies to any finite number of bands. It retains the decay in both frequency indices instead of multiplying two separate worst cases.

Use the manuscript's signed tail bound $d=2C/[N(2N+1)]$ and original squared mixed bound $ab'$. With $H$ any uniform upper bound on the first $N$ frequencies per band, the full score satisfies

$$
 V_\infty\le {H+d+\sqrt{(H-d)^2+4\min(L_N,ab')}\over 2}.
$$

Indeed the form on the two component lengths is bounded above by the two-by-two matrix with diagonals $H,d$ and off-diagonal $\sqrt{\min(L_N,ab')}$. The minimum makes the test at least as strong as the old comparison. No universal strict improvement is claimed. For a relative row tolerance $\delta$, use $(1+\delta)C$ and $(1+\delta)R_*$. All terms in this tail calculation are monotone in their nonnegative data, including $H$ by the variational characterization. The lower endpoint computed for the **old comparison** only bounds that comparison from below. It does not lower-bound $V_\infty$.

## 2. Decimal data and lag integrals

[models.py](models.py) parses all decimal inputs as fractions and normalizes each trace to its stated coupling before averaging the two directed DOS-weighted flows. The common DOS scale is 1000 times the printed or estimated values. Each positive frequency, energy and DOS factor uses the same units as the manuscript, with $k_B=0.08617333262145$ meV/K interpreted as the exact printed decimal.

[bounds.py](bounds.py) uses exact rational operations or integer grid units $1/Q$ with $Q=2^{88}$. Lower endpoints use floor, upper endpoints use ceiling. Products can grow arbitrarily large. Python integers in the verification operations have no fixed word width. Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ follows by the tangent addition law in the first quadrant. Two consecutive partial sums with 24 and 25 terms enclose each arctangent by the alternating series test. Positive interval arithmetic encloses $y_\ell=(E_\ell/(2\pi k_B T))^2$, $C$, and $c_\ell(k)=y_\ell/(y_\ell+k^2)$ using monotonicity in $y_\ell$. Zero lag is one. Weighted sums give enclosures of all lags used in the head.

### Pricing and integer sorting

For $z=E/(2k_BT)$ and $m$ equal time slices, set $t=\exp(-z/m)$. At the left grid points,

$$
 g(q/m)=z{t^{m-q}+t^{m+q}\over1-t^{2m}},\quad 0\le q<m.
$$

The code checks $0\le z/m\le1/8$. The partial sums of degrees 17 and 16 of the alternating exponential series give lower and upper endpoints $l/Q,u/Q$ after rounding outwards. Starting from $P_0=Q$, use $P_{j+1}=\lfloor lP_j/Q\rfloor$. Induction gives $0\le Qt^j-P_j\le w=2m(u-l+1)$ for all $j\le2m$. With $D=Q-P_{2m}>w$, set

$$
 A=\lfloor zQ^2/D\rfloor,\quad B=\lceil zQ^2/(D-w)\rceil,\quad
 G_q=\lfloor A(P_{m-q}+P_{m+q})/Q\rfloor.
$$

Then $0\le Qg(q/m)-G_q\le2(B-A)+\lceil2wB/Q\rceil+1$. Use the maximum error $e$ over energies. No floating exponential is used by the certificate.

At a pair, round the required mass $X$ down to $M/Q$, capacities up to $b_\ell/Q$, and prices down to $G_{\ell q}/Q$. For the stress test use the reduced required mass and enlarged capacities before rounding. Sort the **integer prices** exactly. Even if an ordering differs from the exact price ordering, the integer minimum is a lower bound because the constraints are relaxed and costs are nonnegative. The lower value in grid units is the filled sum divided by $Q$ and rounded down once. Call it $H_q$.

For the reverse error, trim each resulting allocation to its true capacity, then refill to the true mass. Feasibility follows from the original assignment and remains valid under this relaxation. With $M^+=\lceil QX\rceil$ the total refill in grid units is bounded by

$$
 D_*=M^+-M+\sum_\ell(b_\ell-\lfloor Qm_\ell\rfloor).
$$

Trimming cannot raise the lower-price cost. Refill adds at most $D_*\max_{\ell,q}G_{\ell q}/Q$ to that cost in grid units. Correcting all prices adds at most $M^+e/Q$. Thus

$$
 H_q\le Qh(q/m)\le H_q+E,\qquad
 E=1+\left\lceil {D_*\max_{\ell,q}G_{\ell q}+M^+ e\over Q}\right\rceil .
$$

### Exact integration of a step approximation

For $k=0$ average the integer steps. For $k>0$ the cosine coefficient of the lower staircase is

$$
 {1\over Q\pi k}\sum_{q=1}^{m-1}
 (H_q-H_{q-1})\sin(\pi k(m-q)/m).
$$

All jumps are checked nonnegative. A table of sine intervals follows from repeated cosine half angles starting at $\pi/2$, integer square roots rounded outwards, and simultaneous interval sine and cosine addition through the first quadrant. Reflection covers the full period. If $s$ is a tabulated lower sine in grid units and $\epsilon$ the largest table width, replacing all sines by $s$ lowers the numerator in integer arithmetic by at most $\epsilon\sum_q(H_q-H_{q-1})$ in the product units. Division uses the sign-appropriate endpoint of $\pi$. Enlarge both ends by $E/Q$, since the integral of the absolute cosine is at most one. The scalar comparison has only the zeroth lag $h(0)$.

This encloses the specific step comparison $U_{N,m}$ on the original grid. Its validity for every assignment follows from monotonicity of $h$ and the positive quadratic form representation in the manuscript. No crossing search, continuous-time extrapolation or convergence assumption enters the inequality.

## 3. Matrix enclosures and eigenvalue proof

In [head.py](head.py) let $G_{an,an}=d_a p_n$ and $A=G^{1/2}KG^{1/2}$. All entries of $A$ are linear combinations of the preceding lag quantities. Zero transfer cancels on the base diagonal, leaving the row lag at $2n+1$ minus twice the sum of row lags from 1 through $n$. Each pair contributes the sum of its two folded lags to its cross entries and the negative of this sum to both corresponding within-band entries. Thus $A^- \le QA\le A^+$ entrywise with integer matrices. The row stress test scales positive base entries up and negative ones down in magnitude, using the manuscript's nonnegative physical-vector argument. This scaling is applied before subtracting pair penalties.

Let $x>0$ be **any** proposed integer vector, $s=x^TGx$ and $v=G^{1/2}x/\sqrt s$. NumPy proposes vectors only. The test rejects nonpositive or noninteger entries. A lower bound on the head comparison is $x^TA^-x/(Qs)$. For an upper bound form $B$ with diagonal from $A^+$ and off-diagonals $\max(-A^-_{ij}, A^+_{ij})$. Applying the quadratic form to componentwise absolute values and bounding each off-diagonal product by the weighted arithmetic–geometric mean gives

$$
 \lambda_{\max}(K)\le\max_i {(Bx)_i\over Q(Gx)_i}.
$$

The diagonal stays signed. The free baseline is treated by separate bands. The method does not assume that a comparison matrix has nonnegative entries.

### Optional improvement for signed comparisons

For a loose enclosure, subtract $vv^T$ from $K$. In $A$ coordinates this subtracts $(Gx)(Gx)^T/s$, evaluated with outward rounding. Apply the weighted row bound with another positive vector to obtain $\chi\ge\lambda_{\max}(K-vv^T)$. On $v^\perp$ the rank-one term vanishes, so the compression of $K$ there has top at most $\chi$.

Set $h=x^TA^+x/(Qs)$ and choose a scalar $\rho$ on the integer grid. Bound $\|(K-\rho I)v\|^2$ from above by $r^2$ by summing the squared largest absolute interval endpoints of $[(A^\pm/Q)x-\rho Gx]_i$, divided by $G_{ii}s$. Orthogonal projection cannot increase this norm. The two-by-two test on $\operatorname{span}(v)$ and its complement gives

$$
 \lambda_{\max}(K)\le h+{r^2\over h-\chi}\qquad(h>\chi).
$$

This follows by bounding the larger root of the matrix with diagonals $h,\chi$ and off-diagonal $r$. Both the row bound and this residual bound are valid independently of how the vectors were proposed. Final square roots in the two-by-two tail map are enclosed with integer square roots. Reported decimal endpoints are rounded outwards, with one additional last-place unit for portability.

## 4. Which signs are proved

For each grid point the following implications avoid computing every column. A blank CSV entry records a skipped operation.

1. If the old all-frequency $D$ comparison is below one, then $S$ and $U$ are below one, as is the original finite witness. The refined tail rule can only improve these upper bounds.
2. If the original witness exceeds one, the original upper comparisons are all above one, including their head values. Zero extension gives a feasible infinite-frequency score above one.
3. For the remaining points the program checks the original witness, the $S$ head, both sides of the old $U$ comparison and the new tail estimate. A lower bound above one on $S$ or on an upper comparison states that the test is inconclusive. It gives no feasible assignment.
4. The alternative two-band allocation is tested directly when the upper comparison remains inconclusive. Fill the smallest energies first under the original pointwise capacities and the same total. Set each diagonal to the residual. No optimality of this allocation is needed.

The same logic covers both baselines because $U_{N,m}\le S_N\le D_N$ and the tail map is increasing in the head value. The old and new comparisons use the same $N,m$. The result is a sign statement for the optimization over completions, not an interval for a material's physical transition temperature.

## 5. Scope

The certificate assumes the analytical head comparison and signed tail argument in the manuscript. The mixed-block estimate above is an additional mathematical argument. The arithmetic is checked by executable code with explicit inequalities and regression tests. There is no machine-checked proof of the software, the added estimate or the input reconstruction. Repeating the calculations on the same saved spectra tests numerical validity only. The plotted traces, digitization, normalization and physical model can each be wrong.
