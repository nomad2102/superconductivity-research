import Gap

/- Affine endpoint tests for the lower quadratic support of the residual
   energy. The reference residual is fixed across each interval. -/
namespace Gap.Separation
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

def mix (t a b : ℝ) := (1 - t) * a + t * b

lemma mix_positive {t a b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : 0 < a)
    (hb : 0 < b) : 0 < mix t a b := by
  unfold mix
  rcases ht.eq_or_lt with h | h
  · simpa [← h] using ha
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') ha.le) (mul_pos h hb)

variable {ι : Type*} [Fintype ι] {d g D : ι → ℝ}
variable {A B A₁ A₂ B₁ B₂ : ι → ι → ℝ} {t : ℝ}

lemma mix_sum (t : ℝ) (x y : ι → ℝ) :
    (∑ j, mix t (x j) (y j)) = mix t (∑ j, x j) (∑ j, y j) := by
  simp only [mix, sum_add_distrib, mul_sum]

lemma mix_apply (hA : ∀ i j, A i j = mix t (A₁ i j) (A₂ i j))
    (x : ι → ℝ) (i : ι) :
    applyRow A x i = mix t (applyRow A₁ x i) (applyRow A₂ x i) := by
  unfold applyRow
  rw [← mix_sum]
  exact sum_congr rfl (fun j _ => by rw [hA]; unfold mix; ring)

lemma mix_diag (hB : ∀ i j, B i j = mix t (B₁ i j) (B₂ i j))
    (d : ι → ℝ) (i : ι) :
    diag d B i = mix t (diag d B₁ i) (diag d B₂ i) := by
  unfold diag
  simp only [hB, mix_sum]
  unfold mix
  ring

lemma mix_residual (hA : ∀ i j, A i j = mix t (A₁ i j) (A₂ i j))
    (hB : ∀ i j, B i j = mix t (B₁ i j) (B₂ i j))
    (d x : ι → ℝ) (i : ι) :
    residual d A B x i = mix t (residual d A₁ B₁ x i) (residual d A₂ B₂ x i) := by
  unfold residual
  rw [mix_diag hB, mix_apply hA]
  unfold mix
  ring

/-- Quadratic form of the lower support in the paper, with z₀ x = M₀ x.
    The diagonal D is any upper bound over the interval, usually D(b). -/
def tangent (d D g : ι → ℝ) (z₀ : (ι → ℝ) → ι → ℝ) (A B : ι → ι → ℝ)
    (x : ι → ℝ) : ℝ :=
  ∑ i, (x i * residual d A B x i +
    (2 * z₀ x i * residual d A B x i - (z₀ x i)^2) / (D i * (g i)^2))

variable {z₀ : (ι → ℝ) → ι → ℝ}

theorem tangent_lower (hD : ∀ i, 0 < diag d B i) (hu : ∀ i, diag d B i ≤ D i)
    (hg : ∀ i, 0 < g i) (z₀ : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) :
    tangent d D g z₀ A B x ≤ energy d (fun _ => 1) g A B x := by
  unfold tangent energy
  refine sum_le_sum fun i _ => ?_
  rw [one_mul]
  apply add_le_add le_rfl
  have ht := sq_pos_of_pos (hg i)
  have hd := mul_pos (hD i) ht
  have he := mul_le_mul_of_nonneg_right (hu i) ht.le
  refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg _) hd he)
  exact div_le_div_of_nonneg_right
    (by linarith only [sq_nonneg (residual d A B x i - z₀ x i)]) (hd.le.trans he)

theorem tangent_endpoints (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hA : ∀ i j, A i j = mix t (A₁ i j) (A₂ i j))
    (hB : ∀ i j, B i j = mix t (B₁ i j) (B₂ i j))
    (hD : ∀ i, 0 < diag d B i) (hu : ∀ i, diag d B i ≤ D i)
    (hg : ∀ i, 0 < g i)
    (hl : ∀ x, x ≠ 0 → 0 < tangent d D g z₀ A₁ B₁ x)
    (hr : ∀ x, x ≠ 0 → 0 < tangent d D g z₀ A₂ B₂ x)
    (x : ι → ℝ) (hx : x ≠ 0) :
    0 < energy d (fun _ => 1) g A B x := by
  refine lt_of_lt_of_le ?_ (tangent_lower hD hu hg z₀ x)
  have ha : tangent d D g z₀ A B x =
      mix t (tangent d D g z₀ A₁ B₁ x) (tangent d D g z₀ A₂ B₂ x) := by
    unfold tangent
    rw [← mix_sum]
    apply sum_congr rfl
    intro i _
    rw [mix_residual hA hB]
    unfold mix
    ring
  rw [ha]
  exact mix_positive ht ht' (hl x hx) (hr x hx)

#print axioms tangent_lower
#print axioms tangent_endpoints
end
end Gap.Separation

