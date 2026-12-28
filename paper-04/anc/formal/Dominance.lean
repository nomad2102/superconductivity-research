import Gap

/- The integer checker uses 2*Y_ii - sum_j |Y_ij|, including the diagonal.
   Treat the congruence and surjectivity as explicit certificate hypotheses. -/
namespace Gap.Dominance
open Finset
noncomputable section
set_option autoImplicit false

variable {ι : Type*} [Fintype ι]

def form (Y : ι → ι → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, Y i j * y i * y j

def margin (Y : ι → ι → ℝ) (i : ι) : ℝ :=
  2 * Y i i - ∑ j, |Y i j|

def basic (d w : ι → ℝ) (A B : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, w i * (x i * residual d A B x i)

variable {Y R A B : ι → ι → ℝ} {d w g : ι → ℝ} {c h : ℝ}

/-- One pair of off-diagonal terms. Neither sign of the entry is preferred. -/
lemma cross (a u v : ℝ) :
    -|a| * u^2 + -|a| * v^2 ≤ 2 * (a*u*v) := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    linarith only [mul_nonneg ha (sq_nonneg (u+v))]
  · rw [abs_of_nonpos ha]
    linarith only [mul_nonpos_of_nonpos_of_nonneg ha (sq_nonneg (u-v))]

/-- Lower bound with exactly the row margins used by the external certificate. -/
theorem lower (sym : ∀ i j, Y i j = Y j i) (y : ι → ℝ) :
    (∑ i, margin Y i * (y i)^2) ≤ form Y y := by
  classical
  let C := fun i j => ((if i = j then 2 * Y i i else 0) - |Y i j|) * (y i)^2
  have row (i : ι) : (∑ j, C i j) = margin Y i * (y i)^2 := by
    dsimp only [C, margin]
    rw [← sum_mul, sum_sub_distrib]
    simp
  have pair (i j : ι) : C i j + C j i ≤ 2 * (Y i j * y i * y j) := by
    by_cases hij : i = j
    · subst j
      simp only [C, if_true]
      linarith only [mul_le_mul_of_nonneg_right (le_abs_self (Y i i)) (sq_nonneg (y i))]
    · simp only [C, if_neg hij, if_neg (Ne.symm hij), zero_sub, sym j i]
      exact cross _ _ _
  have H : (∑ i, ∑ j, (C i j + C j i)) ≤
      ∑ i, ∑ j, 2 * (Y i j * y i * y j) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => pair i j
  have swap : (∑ i, ∑ j, C j i) = ∑ i, ∑ j, C i j := sum_comm
  simp_rw [sum_add_distrib, ← mul_sum] at H
  rw [swap] at H
  simp_rw [row] at H
  unfold form
  linarith only [H]

theorem positive (sym : ∀ i j, Y i j = Y j i) (strict : ∀ i, 0 < margin Y i)
    (y : ι → ℝ) (hy : y ≠ 0) : 0 < form Y y := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy
  change y k ≠ 0 at hk
  refine lt_of_lt_of_le ?_ (lower sym y)
  exact sum_pos' (fun i _ => mul_nonneg (strict i).le (sq_nonneg _))
    ⟨k, mem_univ k, mul_pos (strict k) (sq_pos_of_ne_zero hk)⟩

/-- A surjective coordinate transformation transfers positivity back through
    the congruence. c absorbs any positive scaling of the integer witness. -/
theorem transfer
    (sym : ∀ i j, Y i j = Y j i) (strict : ∀ i, 0 < margin Y i)
    (onto : Function.Surjective (applyRow R)) (hc : 0 < c)
    (identity : ∀ y, form Y y = c * basic d w A B (applyRow R y))
    (x : ι → ℝ) (hx : x ≠ 0) : 0 < basic d w A B x := by
  obtain ⟨y, rfl⟩ := onto x
  have hy : y ≠ 0 := by
    intro hz
    apply hx
    subst y
    funext i
    simp [applyRow]
  have p := positive sym strict y hy
  rw [identity] at p
  by_contra hn
  exact p.not_le (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_gt hn))

theorem energy_lower (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (hw : ∀ i, 0 < w i) (g x : ι → ℝ) :
    basic d w A B x ≤ energy d w g A B x := by
  unfold basic energy
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i).le
  exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _)
    (mul_nonneg (diag_pos hd hB i).le (sq_nonneg _)))

theorem energy_positive
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j) (hw : ∀ i, 0 < w i)
    (sym : ∀ i j, Y i j = Y j i) (strict : ∀ i, 0 < margin Y i)
    (onto : Function.Surjective (applyRow R)) (hc : 0 < c)
    (identity : ∀ y, form Y y = c * basic d w A B (applyRow R y))
    (g x : ι → ℝ) (hx : x ≠ 0) : 0 < energy d w g A B x :=
  lt_of_lt_of_le (transfer sym strict onto hc identity x hx) (energy_lower hd hB hw g x)

/-- No enclosure witness is needed in the basic case. Construct a positive
    row bound and use the previously audited residual theorem. -/
theorem exclude (s : Solution d A B h) (hB : ∀ i j, 0 ≤ B i j)
    (hw : ∀ i, 0 < w i)
    (balance : ∀ j, (∑ i, w i * B i j) ≤ w j * diag d B j)
    (sym : ∀ i j, Y i j = Y j i) (strict : ∀ i, 0 < margin Y i)
    (onto : Function.Surjective (applyRow R)) (hc : 0 < c)
    (identity : ∀ y, form Y y = c * basic d w A B (applyRow R y)) :
    s.gap = 0 := by
  let g := fun i => (∑ j, |A i j|) / d i + 1
  have hg (i : ι) : 0 < g i :=
    add_pos_of_nonneg_of_pos (div_nonneg (sum_nonneg fun j _ => abs_nonneg _)
      (s.dpos i).le) zero_lt_one
  have row (i : ι) : (∑ j, |A i j|) ≤ d i * g i := by
    dsimp only [g]
    rw [mul_add, mul_one, mul_comm (d i), div_mul_cancel₀ _ (s.dpos i).ne']
    exact le_add_of_nonneg_right (s.dpos i).le
  exact s.signed_from_rows hB hw hg balance
    (energy_positive s.dpos hB hw sym strict onto hc identity g) row

#print axioms lower
#print axioms positive
#print axioms transfer
#print axioms energy_lower
#print axioms energy_positive
#print axioms exclude

end
end Gap.Dominance
