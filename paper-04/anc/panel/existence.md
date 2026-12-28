# Independent checks of nonzero solutions

[Verifier](existence.py) · [100 witnesses](existence.npz) · [Exact inequalities](existence.csv) · [Exclusion radii](robust.md) · [Additional cutoff case](existence-extra.csv)

**All 100 remaining finite systems admit a nonzero real solution.** A local contraction proves existence and uniqueness *inside one box* in each case. It does not prove global uniqueness, global stability or a thermodynamic phase transition. The equation is odd and the opposite sign also solves it. The 110 exclusions and these 100 cases are disjoint and cover the original panel.

These certificates were constructed **after** the numerical solutions were obtained. The solver proposes a point. The test then checks an entire neighborhood using only integers. It does not assume the solver or its numerical inverse is accurate. Each of the 100 checks works for perturbations of every entry in the finite lag and repulsion arrays by up to 10⁻¹² in absolute value. The radii in the dimensionless gap coordinate never exceed 10⁻⁷. This complements the exclusion bound. The [Lean companion](../formal/README.md) checks the row inequalities. The connection to matrix products and analytic error bounds has explicit hypotheses. The executable replay checks the products separately.

## Equation and interval

Write yᵢ = Δᵢ/(h dᵢ), t(s) = (1+s²)⁻¹ᐟ², u(s) = s t(s). In this note A and B are the real **unscaled** matrices. In the code they are stored as integers in units 1/S with S = 10¹². Let f and its Jacobian J be

    f(y) = y ⊙ (d + B t(y)) − A u(y)
    J(y) = diag(d + B t(y)) − (A + diag(y) B diag(y)) diag(t(y)³).

Indeed t′(s) = −s t(s)³ and u′(s) = t(s)³. Every finite root gives the original positive-denominator equation by taking Δᵢ = h dᵢ yᵢ and Rᵢ = h dᵢ √(1+yᵢ²). No sign restriction is imposed on the gap.

Choose P = 10¹⁵. Each proposal is an integer vector X and an integer matrix Y. Set c = X/P, R = Y/P, where R here denotes a preconditioner, distinct from the energy denominator Rᵢ. We test the map F(y) = y − R f(y) in a closed infinity-norm ball of radius r = 1/D about c. All matrix norms below use absolute row sums. Row-wise bounds are kept until the final maximum.

With Tᵢ = floor(P²/√(P² + Xᵢ²)), integer squaring checks that Tᵢ/P ≤ t(cᵢ) < (Tᵢ+1)/P. Exact integer arithmetic suffices for the check. Write a = |A|1, b = B1, v = |c| and m for the dimension. For the perturbation p of each packed coefficient, |δA| ≤ 3p and |δB| ≤ 2p entrywise. The verifier checks that B remains nonnegative. For all 100 cases p = 10⁻¹².

## Error bounds

At the nominal center use T/P in place of t(c), retaining c exactly. The absolute error of each component of f, including input perturbations, is at most

    (v ⊙ b + |A| v) / P + m p (2v + 3).

For J(c) also round each resulting entry down to a multiple of 1/P, giving K/P. Using |t| ≤ 1, |u| ≤ 1, |t′| ≤ 1 and the factor 3 for cubing a number in [0,1], the error row sums are bounded by

    (b + 3[v ⊙ (B v) + a] + m 1) / P + m p (5 + 2v).

For y in the ball, the absolute row sums of J(y) − J(c) for the *same perturbed coefficients* are bounded by r times

    ℓ = (2 + 3v) ⊙ (b + 2m p) + 3(a + 3m p).

To see this, use |t′| ≤ 1, |t″| ≤ 3 and |u″| ≤ 3. In the difference of diag(y) B diag(t′(y)) and its value at c, change the first factor first while holding t′(y) fixed. Then change t′ with the first factor set to diag(c). This costs r(1 + 3v) times the relevant row sum of B. The variation in diag(B t) adds one more such row sum times r.

## Exact decision

The verifier stores three nonnegative integer vectors H, Q and U. The corresponding row bounds are

- H/(S P³) for |R f(c)|, including the center errors above.
- Q/(S P⁴) for the absolute row sums of I − R J(c), including the rounding of K/P.
- U/(S P²) for |R| ℓ.

For every row the verifier checks the strict integer inequality

    D² P H + D Q + P² U < D S P⁴.

Dividing gives a bound on D |R f(c)| plus the maximum local derivative row sum strictly below one. Thus F takes the ball into itself and contracts there. The Banach fixed-point theorem gives a unique fixed point in the ball. The bound on I − R J(c) also implies R J(c) is invertible. Both factors are square, so R is invertible and the fixed point solves f = 0. Finally D max|X| > P excludes zero from the ball. The last two columns in the output are the maximum left side and common right side, in integers.

## Replay

Run `python -B existence.py` in this directory with NumPy. It reads the forecast seal, forecasts, coefficient and congruence archives, and the stored existence witnesses and table. The complementary 100 keys are exactly the keys without a signed congruence witness. Use `python -B existence.py --extra` for the separate AlV3 follow-up. The extra case passes at p = 0 only with the tested radii. The follow-up is outside the original 210. Use `--create` in a separate copy to regenerate proposed witnesses from the stored numerical solutions. This last step also needs the material inputs for the extra case.
