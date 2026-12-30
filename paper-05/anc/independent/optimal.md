# Certifying a maximizer on the original two-band grid

This follow-up is separate from the time-step method in [proof.md](proof.md). It gives a **sufficient test** for exact finite optimality of an explicit assignment. The test can fail on other spectra. The proof uses the physical kernel and an auxiliary signed matrix. It does not require positivity of the time-envelope eigenvector or equality in the manuscript's time relaxation.

## 1. Coordinates and a monotonicity fact

Work first with any finite band count, nonzero rows in aggregate, and $N$ positive frequencies. In the notation of [the manuscript](../../main.tex), write

$$
 G_{in,in}=d_i p_n,\quad x_{in}=y_{in}/\sqrt{d_i p_n},\quad
 A=G^{1/2}KG^{1/2}=P-M .
$$

Here $P$ is the symmetric pairing matrix with entries
$\sum_\ell f_{\ell ij}[c_\ell(|n-m|)+c_\ell(n+m+1)]$,
and $M_{in,in}=\sum_\ell r_{\ell i}(1+2\sum_{k=1}^n c_\ell(k))$.
Write $C_\ell$ for the folded lag matrix inside the brackets. The Gram representation implies $C_\ell\succeq0$ by congruence. The eigenvalue is the top of $K$ or, equivalently, the largest generalized eigenvalue of $(A,G)$.

**Lemma.** A maximizing physical vector $x$ can be chosen nonnegative with each $x_{in}$ nonincreasing in $n$.

*Proof.* The physical top $\lambda$ is strictly positive. Use equal $x_{i0}=1$ in each band, with all higher coordinates zero. The pairing at zero transfer cancels its normal counterpart and the folded positive-transfer term remains. Define $D=\lambda G+M$, which is positive diagonal and increasing within each band. Then $D-P\succeq0$ is singular. The matrix $B=D^{-1/2}PD^{-1/2}$ is symmetric and entrywise nonnegative with largest eigenvalue 1. Its spectrum lies in $[-1,1]$ since $|v^TBv|\le |v|^TB|v|$. The eigenspace at 1 contains a nonzero nonnegative vector by the same inequality.

The operator $P$ preserves the cone of nonnegative bandwise decreasing sequences. Each such input is a nonnegative combination of prefixes $1_{0\le m\le h}$ in a single band. For a single folded lag and such a prefix,

$$
 b_n=\sum_{m=0}^h [c(|n-m|)+c(n+m+1)]
 =\sum_{k=n-h}^{n+h+1}c(|k|),\qquad
 b_n-b_{n+1}=c(|n-h|)-c(n+h+2)\ge0.
$$

The nonnegative linear combination of these images also decreases. Multiplication by $D^{-1}$ preserves the cone. Starting at the all-ones vector, iterate $(I+D^{-1}P)/2$. Similarity to $(I+B)/2$ gives convergence to $D^{-1/2}$ times the orthogonal projection of $D^{1/2}\mathbf 1$ onto the eigenspace of $B$ at 1. This limit is nonzero by the positive overlap with the nonnegative eigenvector. It belongs to the closed cone and solves $Px=Dx$, proving the lemma. No irreducibility is required.

## 2. Exact reduction of row uncertainty

The uncertainty set permits each row entry to vary independently by up to the fraction $\delta\in[0,1)$ with fixed support and DOS, and each interband total to be **at least** $(1-\delta)X_{ij}$. Write $s=1+\delta$ and $\eta=(1-\delta)/s$. The finite-section supremum over these perturbed models equals $s$ times the supremum with the original rows and totals $\eta X_{ij}$.

Indeed, at the maximizing vector from Section 1, adding a line to the diagonal of one band changes the numerator of its Rayleigh quotient by the added weight times

$$
 \sum_{n,m=0}^{N-1} c(n+m+1)x_nx_m
 +2\sum_{n=1}^{N-1}\sum_{k=1}^n c(k)x_n(x_{n-k}-x_n)\ge0.
$$

Thus raising every row to its upper endpoint by increasing only diagonal weights cannot decrease the top value. Trim pair weights down to the required totals, adding the removed weight to both corresponding diagonal entries to maintain the rows. This removes positive semidefinite penalties and cannot decrease the top value either. The resulting subclass belongs to the uncertainty set. Common division of its flows by $s$ yields exactly the claimed fixed-row problem. All these operations are on **physical assignments**. The time-envelope matrix never needs the cone property. The identity also holds for the all-frequency supremum by taking the supremum over finite sections, using density. The verification below needs only the finite identity and a separate uniform tail bound.

At $\delta=0$ this includes the fixed-total problem. For any number of bands the reduced problem admits the time-step bound, now applied after increasing whole rows together. This improved comparison is called the cone step bound in [the output](optimal.csv).

## 3. A lower penalty from two extremal fills

For two bands with original row capacities $m_\ell=\min(r_{\ell1},r_{\ell2})$, fill a fixed total $\eta X_{12}$ at the lowest energies first to get $t^-$, or highest first to get $t^+$. Fill at most one partial line. Let

$$
 P_t=\sum_\ell t_\ell C_\ell,\quad P_-=P_{t^-},\quad P_+=P_{t^+},\quad R=P_+-P_- .
$$

Every entry of $C_\ell$ increases weakly with energy because each lag does. For any feasible $t$, the ordinary exchange argument therefore gives

$$
 0\le\Delta:=P_t-P_-\le R\qquad\text{entrywise}.
$$

No semidefinite ordering between $P_+$ and $P_-$ is presumed. Let $u$ be any strictly positive vector of length $N$. For a symmetric entrywise nonnegative $L$, define $D_L(u)=\operatorname{diag}((Lu)_n/u_n)$. Then

$$
 z^T[D_L(u)-L]z={1\over2}\sum_{n,m} L_{nm}u_nu_m(z_n/u_n-z_m/u_m)^2\ge0.
$$

Taking $L=R-\Delta$ yields

$$
 P_t-[P_+-D_R(u)]
 =D_{R-\Delta}(u)-(R-\Delta)+D_\Delta(u)\succeq0 .
$$

Let $Jx=x_1-x_2$ in congruent coordinates. Write $A_-$ and $A_+$ for the two physical matrices $A$ at the low- and high-energy fills. Each equals the row base minus $J^TP_\pm J$. Hence

$$
 A_t\preceq H(u):=A_+ + J^T D_R(u)J,\qquad
 H(u)-A_-=J^T[D_R(u)-R]J\succeq0 .
$$

If $x_*$ is a top generalized eigenvector of $A_-$ and $u_*=Jx_*>0$, this last slack annihilates $x_*$. Thus its eigenvalue $\lambda_-$ is also an eigenvalue of $H(u_*)$. To conclude global optimality **one must still bound the other modes**. If the second generalized eigenvalue of $H(u_*)$ is strictly below $\lambda_-$, then

$$
 \max_t \lambda_{\max}(G^{-1/2} A_t G^{-1/2})
 =\lambda_{\max}(G^{-1/2}H(u_*)G^{-1/2})
 =\lambda_-.
$$

The maximizer is unique for these fixed rows, fixed total and distinct positive energies. A different fill must move some positive mass from lower to higher energies. In every matrix entry the lag $c(n+m+1)$ increases strictly with energy, so $\Delta$ is entrywise strictly positive. A second attaining assignment would require its maximizing generalized eigenvector to belong to the simple top eigenspace of $H(u_*)$, hence to be proportional to $x_*$. Yet $u_*^T\Delta u_*>0$ makes the score strictly lower there. This proves uniqueness in the reduced fixed-row problem. No uniqueness claim is needed for the unreduced uncertainty set.

This is a conditional optimality test for a finite section. It does not assert that the same fill maximizes the full infinite-frequency problem.

## 4. Certifying the unknown eigenvector and the second mode

Here is the check implemented by [optimal.py](optimal.py). Calculations through this section use the original rows and total $\eta X_{12}$, before multiplying eigenvalues by $s$ for the stressed model.

1. Choose a positive integer trial vector $x$ in congruent coordinates. Set $a=x^TGx$, $v=G^{1/2}x/\sqrt{a}$, $K_-=G^{-1/2}A_-G^{-1/2}$ and $w=Jx$. In these examples the first band is the $\sigma$ band. Take $e=\lceil\max_i x_i/10^{10}\rceil$ and check $w_i>2e$ at every frequency. The sign is certified separately for each model.
2. With integer upper endpoints for $R$ in grid units, calculate a diagonal $D^+$ by rounding each $\sum_j R^+_{ij}(w_j+2e)/(w_i-2e)$ upwards to the grid. Thus $D^+\succeq D_R(u)$ throughout the componentwise interval $w-2e\le u\le w+2e$. This step uses only the trial box. It does not assume that the exact eigenvector is inside. Form $\overline H=A_++J^TD^+J$. The unconditional inequality $\overline H\succeq H(w)\succeq A_-$ already holds.
3. Bound $\lambda_{\max}(G^{-1/2}\overline H G^{-1/2}-vv^T)$ above by $\chi$ with the integer weighted row test in [proof.md](proof.md). On $v^\perp$ the subtracted term vanishes. By the min–max characterization, $\lambda_2(K_-)\le\lambda_2(G^{-1/2}\overline H G^{-1/2})\le\chi$.
4. Let $\rho$ be the downward grid rounding of the Rayleigh lower bound for $x$. Verify $\chi<\rho\le v^TK_-v$. Enclose $\|(K_--\rho I)v\|^2\le r^2$ with interval matrix products as in [proof.md](proof.md). The top of $K_-$ is simple. Choose its Euclidean unit eigenvector $v_*$ with $\langle v,v_*\rangle\ge0$. Expanding $v$ in an orthonormal eigenbasis gives $1-\langle v,v_*\rangle^2\le r^2/(\rho-\chi)^2$. Therefore $\|v-v_*\|^2\le2r^2/(\rho-\chi)^2$. The code verifies the exact integer or rational inequality

$$
 2ar^2\le (\min_i G_{ii})e^2(\rho-\chi)^2.
$$

It follows that $x_*=\sqrt a\,G^{-1/2}v_*$ lies within $e$ of $x$ in each coordinate. Hence $u_*=Jx_*$ is strictly positive in the prescribed box. This argument breaks any potential circular dependence between the box and the eigenvalue test.

5. Now $H(u_*)\preceq\overline H$, so $\lambda_2(G^{-1/2}H(u_*)G^{-1/2})\le\chi<\rho\le\lambda_-$. Section 3 gives exact global optimality. The numerical enclosures of the two extreme scores and of $\overline H$ use the independent row and residual checks. Closeness of the scores is a diagnostic. The proof of equality uses the annihilated slack and strict gap.

This method needs a trial direction but never assumes that the floating eigensolver discovered the correct mode, sign pattern or accuracy. Every assertion about the true eigenvector follows from integer bounds.

## 5. Reading the records

- Each row of [optimal.csv](optimal.csv) concerns one panel, temperature and percentage. For the two-band cases, low and high refer to the two **energy orders**. A higher-energy fill can have a lower score. The low interval also encloses the exact maximum and the top of $H(u_*)$. The comparison interval refers to the more conservative matrix $\overline H$.
- The score columns, residual and complement upper estimates include the factor $s$. The minimum difference lower estimate is $(\min w-2e)/\max x$ rounded down. The coordinate error ceiling is $e/\max x$ rounded up. The output has ten decimal places with outward rounding, so very small residuals display at the reporting resolution. Exact checks take place before rounding.
- For the three-band cases the low interval instead describes one feasible assignment with projected interband profiles multiplied by $1-\delta$, rows by $1+\delta$, and diagonal residuals restored. The primary upper bounds are from the earlier row test or its cone improvement. There is no three-band optimality claim.
- The upper column includes the mixed-frequency correction from [proof.md](proof.md). The cone step column is evaluated only where the preceding stress rule fails and the chosen witness is still below one. A witness above one is evidence of **existence** of a completion in the uncertainty set at that level. It makes no statement about the likelihood of that completion.
