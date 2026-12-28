import Separation
import SeparationBridge
import SeparationSupport

/- The three impossibility statements in Theorem 6, with no unverified
   numerical premises. For the two-step bound we use one signed test row
   per output index, followed by a homogeneous quadratic in the endpoint
   weights. This avoids subdividing the coupling interval. -/
namespace Gap.Separation
open Finset Bounds
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

lemma d_pos (i : I) : 0 < eisD i := by unfold eisD; positivity

lemma b_nonneg {l : ℝ} (hl : 0 ≤ l) (i j : I) : 0 ≤ eisB l i j := by
  have hk : (↑(i.val - j.val + (j.val - i.val) : ℕ) : ℝ) ≤
      ↑(i.val + j.val + 1 : ℕ) := by
    exact_mod_cast (show i.val - j.val + (j.val - i.val) ≤ i.val + j.val + 1 by omega)
  unfold eisB eisLag
  exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (add_le_add le_rfl (pow_le_pow_left (by positivity) hk 2)))

lemma mix_a (t l r : ℝ) (i j : I) :
    eisA (mix t l r) i j = mix t (eisA l i j) (eisA r i j) := by
  unfold eisA eisLag mix
  ring

lemma mix_b (t l r : ℝ) (i j : I) :
    eisB (mix t l r) i j = mix t (eisB l i j) (eisB r i j) := by
  unfold eisB eisLag mix
  ring

lemma segment {l : ℝ} (hl : 1.15 ≤ l) (hr : l ≤ 1.15622) :
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ l = mix t (point left) (point right) := by
  refine ⟨(l - 1.15) / (1.15622 - 1.15), div_nonneg (sub_nonneg.mpr hl) (by norm_num),
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 1.15622 - 1.15)).mpr (by linarith), ?_⟩
  unfold mix point left right
  norm_num
  ring

theorem q_bound {l : ℝ} (hl : 1.15 ≤ l) (hr : l ≤ 1.15622)
    (i : I) (hi : 0 < vec q i) :
    residual eisD (eisA l) (eisB l) (vec q) i < -98 := by
  obtain ⟨t, ht, ht', rfl⟩ := segment hl hr
  have hq : 0 < q i := by unfold vec at hi; exact_mod_cast hi
  obtain ⟨hu, hv⟩ := (supportQ i).2 hq
  rw [mix_residual (mix_a t (point left) (point right)) (mix_b t (point left) (point right))]
  have hc := mix_positive ht ht' (sub_pos.mpr (q_endpoint (n := left) hu))
    (sub_pos.mpr (q_endpoint (n := right) hv))
  unfold mix at *
  linarith only [hc]

/-- Positivity of the diagonal and mixed coefficients certifies all
    quadratics needed for the lower bound at every coupling. -/
lemma entry_bound {l : ℝ} (hl : 1.15 ≤ l) (hr : l ≤ 1.15622) (i k : I) :
    0 ≤ excess l l i k := by
  obtain ⟨t, ht, ht', rfl⟩ := segment hl hr
  obtain ⟨hu, hv, hw⟩ := mixed_real i k
  have he (x y : ℝ) :
      excess (mix t x y) (mix t x y) i k =
        (1-t)^2 * excess x x i k + t^2 * excess y y i k +
          ((1-t)*t) * (excess x y i k + excess y x i k) := by
    unfold excess
    rw [mix_apply (mix_a t x y), mix_diag (mix_b t x y), mix_diag (mix_b t x y),
      mix_a t x y]
    unfold mix
    ring
  rw [he]
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) hu)
    (mul_nonneg (sq_nonneg _) hv)) (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht') ht) hw)

lemma v_pos (i : I) : 0 < vec v i := by
  unfold vec
  exact_mod_cast (supportV i).1

lemma test_abs (i j : I) : |vec (test i) j| = vec v j := by
  have hv := v_pos j
  unfold vec at *
  unfold test
  split_ifs <;> simp [abs_of_pos hv]

theorem v_bound {l : ℝ} (hl : 1.15 ≤ l) (hr : l ≤ 1.15622) (i : I) :
    (1002 / 1000) * vec v i < applyRow (lowerPair eisD (eisA l) (eisB l)) (vec v) i := by
  let A := eisA l
  let B := eisB l
  let z := invD eisD B
  let u := vec (test i)
  have hD (j : I) : 0 < diag eisD B j :=
    diag_pos d_pos (b_nonneg (show 0 ≤ l from le_trans (by norm_num) hl)) j
  have hrow : (1002 / 1000) * vec v i < ∑ k, (floorEntry i k : ℝ) := by
    rw [← sum8_cast]
    have hv : 1002 * (v i : ℝ) < 1000 * (sum8 (floorEntry i) : ℝ) := by
      exact_mod_cast (supportV i).2
    unfold vec
    linarith only [hv]
  have hterm (k : I) : (floorEntry i k : ℝ) ≤ z i * (A i k * (z k * applyRow A u k)) := by
    have hx := entry_bound hl hr i k
    unfold excess at hx
    calc
      _ ≤ A i k * applyRow A u k / (diag eisD B i * diag eisD B k) := by
        rw [le_div_iff₀ (mul_pos (hD i) (hD k)), ← mul_assoc]
        exact sub_nonneg.mp hx
      _ = _ := by dsimp only [z, invD]; ring
  have hz : 0 ≤ z i := (div_pos one_pos (hD i)).le
  calc
    _ < ∑ k, (floorEntry i k : ℝ) := hrow
    _ ≤ ∑ k, z i * (A i k * (z k * applyRow A u k)) := sum_le_sum fun k _ => hterm k
    _ = z i * applyRow (pair A z) u i := by rw [← mul_sum, ← paired_mul]; rfl
    _ ≤ z i * applyRow (mag (pair A z)) (vec v) i := by
      apply mul_le_mul_of_nonneg_left _ hz
      exact (le_abs_self _).trans (row_le (M := pair A z) (U := mag (pair A z))
          (fun _ _ => le_rfl) (fun j => (test_abs i j).le) i)
    _ = _ := by
      unfold applyRow lowerPair
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)

theorem three_obstructions {l : ℝ} (hl : 1.15 ≤ l) (hr : l ≤ 1.15622) :
    (∀ w : I → ℝ, (∀ i, 0 < w i) →
      Dominance.basic eisD w (eisA l) (eisB l) (vec q) < 0) ∧
    (∀ w : I → ℝ, (∀ i, 0 < w i) →
      ∃ i, 1 < ∑ j, max (|eisA l i j / eisD j| * (w j / w i) - eisB l i j / eisD i) 0) ∧
    (∀ c b w : I → ℝ, (∀ k, |invD eisD (eisB l) k - c k| ≤ b k) →
      (∀ i, 0 < w i) → ∃ i, w i < applyRow (boxPair (eisA l) c b) w i) := by
  have hq (i : I) : 0 ≤ vec q i := by unfold vec; exact_mod_cast (supportQ i).1
  have hne : ∃ i, 0 < vec q i := by
    refine ⟨0, ?_⟩
    unfold vec
    exact_mod_cast (show 0 < q 0 by decide)
  have hm (i : I) (hi : 0 < vec q i) :
      residual eisD (eisA l) (eisB l) (vec q) i < 0 := (q_bound hl hr i hi).trans (by norm_num)
  refine ⟨fun _ hw => signed_obstruction hq hne hm hw,
    fun _ hw => clipped_obstruction d_pos hq hne hm hw, ?_⟩
  intro c b w hb hw
  have hv (i : I) : vec v i < applyRow (lowerPair eisD (eisA l) (eisB l)) (vec v) i :=
    lt_trans (by linarith only [v_pos i]) (v_bound hl hr i)
  exact two_step_obstruction (diag_pos d_pos (b_nonneg (le_trans (by norm_num) hl))) v_pos hv hb hw

#print axioms q_bound
#print axioms v_bound
#print axioms three_obstructions
end
end Gap.Separation

