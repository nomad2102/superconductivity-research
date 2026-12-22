import AreaDominated
import AreaSecant

/- For x ≥ 16 the constant test weight suffices. Bounding the first four
   terms by 1/12 and telescoping the rest avoids logarithms and floors. -/
namespace Area
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

private lemma unit_coef (k : ℕ) :
    coef (fun _ => 1) 0 (k+1) ≤ 4 / (3*((k:ℝ)+1)) := by
  have h : coef (fun _ => 1) 0 (k+1) = 1/(2*(k:ℝ)+3) + 1/(2*(k:ℝ)+1) := by
    unfold coef back d p
    simp only [Nat.zero_add, Nat.not_succ_le_zero, if_false, Nat.sub_zero,
      Nat.add_sub_cancel, sub_zero, div_one]
    push_cast
    ring
  have e : 4 / (3*((k:ℝ)+1)) - (1/(2*(k:ℝ)+3) + 1/(2*(k:ℝ)+1)) =
      4*k*((k:ℝ)+2) / (3*((k:ℝ)+1)*(2*(k:ℝ)+3)*(2*(k:ℝ)+1)) := by
    field_simp
    ring
  rw [h, ← sub_nonneg, e]
  positivity

private lemma far_first {x : ℝ} (hx : 16 ≤ x) (k : ℕ) :
    line x (k+1) * coef (fun _ => 1) 0 (k+1) ≤ 1/12 := by
  have hx' : 0 < x := by linarith
  have hf : line x (k+1) ≤ 1/16 := by
    unfold line
    rw [div_le_div_iff (by positivity) (by positivity)]
    nlinarith [sq_nonneg ((k+1:ℕ):ℝ), mul_le_mul_of_nonneg_left hx hx'.le]
  have hc : coef (fun _ => 1) 0 (k+1) ≤ 4/3 := by
    apply le_trans (unit_coef k)
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith [(Nat.cast_nonneg (α := ℝ) k)]
  calc
    _ ≤ line x (k+1) * (4/3) :=
      mul_le_mul_of_nonneg_left hc (line_pos hx'.le _)
    _ ≤ 1/16 * (4/3) := mul_le_mul_of_nonneg_right hf (by norm_num)
    _ = 1/12 := by norm_num

private lemma far_step {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 0 < k) :
    line x (k+1) * coef (fun _ => 1) 0 (k+1) ≤
      2 / (3*(k:ℝ)) - 2 / (3*((k:ℝ)+1)) := by
  have hf : line x (k+1) ≤ 1/(2*((k:ℝ)+1)) := by
    unfold line
    push_cast
    rw [div_le_div_iff (by positivity) (by positivity)]
    nlinarith [sq_nonneg (x-((k:ℝ)+1))]
  apply le_trans (mul_le_mul_of_nonneg_left (unit_coef k) (line_pos hx _))
  apply le_trans (mul_le_mul_of_nonneg_right hf (by positivity))
  have e : 2 / (3*(k:ℝ)) - 2 / (3*((k:ℝ)+1)) -
      1/(2*((k:ℝ)+1)) * (4/(3*((k:ℝ)+1))) = 2 / (3*(k:ℝ)*((k:ℝ)+1)^2) := by
    field_simp
    ring
  rw [← sub_nonneg, e]
  positivity

theorem far_row {x : ℝ} (hx : 16 ≤ x) (J : ℕ) :
    row (line x) (fun _ => 1) 0 J ≤ 1/2 := by
  have first (m : ℕ) : row (line x) (fun _ => 1) 0 m ≤ (m:ℝ) * (1/12) := by
    induction m with
    | zero => simp [row]
    | succ m ih =>
      unfold row at *
      rw [sum_range_succ, Nat.cast_succ]
      linarith only [ih, far_first hx m]
  rcases le_total J 4 with h | h
  · have h' : (J:ℝ) ≤ 4 := by exact_mod_cast h
    linarith only [first J, h']
  · have hs : row (line x) (fun _ => 1) 0 J + 2/(3*(J:ℝ)) ≤ 1/2 := by
      induction J, h using Nat.le_induction with
      | base =>
        have h4 := first 4
        norm_num at h4 ⊢
        linarith only [h4]
      | succ k hk ih =>
        have ht := far_step (show 0 ≤ x by linarith) (show 0 < k by omega)
        unfold row at ih ⊢
        rw [sum_range_succ, Nat.cast_succ]
        linarith only [ih, ht]
    exact (le_add_of_nonneg_right (by positivity)).trans hs

theorem far {x : ℝ} {f : ℕ → ℝ} (hx : 16 ≤ x)
    (hf : ∀ j, 0 < j → 0 ≤ f j) (hfu : ∀ j, 0 < j → f j ≤ line x j)
    (n : ℕ) (y : ℕ → ℝ) : form f n y ≤ 0.725293212 * energy n y := by
  refine finiteDominated (w := fun _ => 1) (N := 0) hf hfu
    (line_decr (by linarith)) (fun _ => zero_lt_one) (fun _ => le_rfl)
    (fun _ _ => rfl) (fun i hi hi' => by omega) ?_ n y
  intro i hi J _
  rw [show i = 0 by omega]
  exact (far_row hx J).trans (by norm_num)

end
end Area
