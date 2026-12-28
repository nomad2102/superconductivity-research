import SeparationEnclosure
import SeparationTables
import Strict
import Mathlib.Data.Real.Sqrt

/- Theorem 6. The successful test and all three obstructions concern
   the same finite matrices and the same closed coupling interval. -/
namespace Gap.Separation
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The weight vector is fixed to one. The enclosure is required for all
    normalized magnitudes satisfying the row bounds, including those of
    both real and complex solutions. -/
def Success (l : ℝ) : Prop :=
  ∃ g : I → ℝ, (∀ i, 0 < g i) ∧
    (∀ j, (∑ i, 1 * eisB l i j) ≤ 1 * diag eisD (eisB l) j) ∧
    (∀ t z, Input l t z → ∀ i, z i ≤ g i) ∧
    (∀ x, x ≠ 0 → 0 < energy eisD (fun _ => 1) g (eisA l) (eisB l) x)

variable {l : ℝ}

lemma unit_balance (l : ℝ) (j : I) :
    (∑ i, 1 * eisB l i j) ≤ 1 * diag eisD (eisB l) j := by
  have h (i : I) : eisB l i j = eisB l j i := by
    unfold eisB
    rw [add_comm (i.val - j.val), add_comm i.val j.val]
  simp only [one_mul, diag]
  calc
    _ = ∑ i, eisB l j i := sum_congr rfl (fun i _ => h i)
    _ ≤ _ := le_add_of_nonneg_left (d_pos j).le

theorem interval_success {n m : ℕ} {r : Step} {steps : List Step}
    {w : I → ℤ} {R L : I → I → ℤ}
    (hc : chain n m zeroBox (steps ++ [r]) = true)
    (hw : WeightOK m r.g w)
    (hl : StrictRows (remainder n m n w L))
    (hr : StrictRows (remainder n m m w R))
    (hnm : point n < point m)
    (hn : point n ≤ l) (hm : l ≤ point m) : Success l := by
  refine ⟨cap r.g, cap_pos hw, unit_balance l,
    fun _ _ hi => enclosure hn hm hnm hi steps hc, ?_⟩
  have hd := diag_pos d_pos (b_nonneg ((point_nonneg n).trans hn))
  have hu (i : I) : diag eisD (eisB l) i ≤ upperD r.g w i :=
    (add_le_add le_rfl (sum_le_sum fun j _ => b_mono hm i j)).trans (upperD_le hw i)
  obtain ⟨u, h, h', rfl⟩ := interpolate hn hm hnm
  exact tangent_endpoints h h' (mix_a u _ _) (mix_b u _ _) hd hu (cap_pos hw)
    (endpoint_pos hw hl) (endpoint_pos hw hr)

/-- All five subintervals include both of their endpoints. -/
theorem residual_success (hl : 1.15 ≤ l) (hr : l ≤ 1.15622) : Success l := by
  have h₀ : point 57500 ≤ l := by simpa [show point 57500 = 1.15 by norm_num [point]] using hl
  have h₅ : l ≤ point 57811 := by simpa [show point 57811 = 1.15622 by norm_num [point]] using hr
  rcases le_total l (point 57650) with h₁ | h₁
  · exact interval_success Piece1.checked Piece1.weight Piece1.rowsL Piece1.rowsR
      (by norm_num [point]) h₀ h₁
  rcases le_total l (point 57750) with h₂ | h₂
  · exact interval_success Piece2.checked Piece2.weight Piece2.rowsL Piece2.rowsR
      (by norm_num [point]) h₁ h₂
  rcases le_total l (point 57800) with h₃ | h₃
  · exact interval_success Piece3.checked Piece3.weight Piece3.rowsL Piece3.rowsR
      (by norm_num [point]) h₂ h₃
  rcases le_total l (point 57810) with h₄ | h₄
  · exact interval_success Piece4.checked Piece4.weight Piece4.rowsL Piece4.rowsR
      (by norm_num [point]) h₃ h₄
  exact interval_success Piece5.checked Piece5.weight Piece5.rowsL Piece5.rowsR
    (by norm_num [point]) h₄ h₅

theorem separation (hl : 1.15 ≤ l) (hr : l ≤ 1.15622) :
    Success l ∧
    (∀ w : I → ℝ, (∀ i, 0 < w i) →
      Dominance.basic eisD w (eisA l) (eisB l) (vec q) < 0) ∧
    (∀ w : I → ℝ, (∀ i, 0 < w i) →
      ∃ i, 1 < ∑ j, max (|eisA l i j / eisD j| * (w j / w i) - eisB l i j / eisD i) 0) ∧
    (∀ c b w : I → ℝ, (∀ k, |invD eisD (eisB l) k - c k| ≤ b k) →
      (∀ i, 0 < w i) → ∃ i, w i < applyRow (boxPair (eisA l) c b) w i) :=
  ⟨residual_success hl hr, three_obstructions hl hr⟩

/-- Application to the actual equations. x and y are the real and
    imaginary parts of the normalized gap. -/
theorem complex_exclusion (hl : 1.15 ≤ l) (hr : l ≤ 1.15622)
    {t x y : I → ℝ} (ht : ∀ i, 0 < t i)
    (hn : ∀ i, (t i)^2 * (1 + (x i)^2 + (y i)^2) = 1)
    (hx : ∀ i, (eisD i + applyRow (eisB l) t i) * x i = applyRow (eisA l) (coord t x) i)
    (hy : ∀ i, (eisD i + applyRow (eisB l) t i) * y i = applyRow (eisA l) (coord t y) i) :
    x = 0 ∧ y = 0 := by
  obtain ⟨g, hg, hb, hc, he⟩ := residual_success hl hr
  let z (i : I) := Real.sqrt ((x i)^2 + (y i)^2)
  have hz (i : I) : 0 ≤ z i := Real.sqrt_nonneg _
  have hz2 (i : I) : (z i)^2 = (x i)^2 + (y i)^2 := Real.sq_sqrt (by positivity)
  have hunit (i : I) : (t i)^2 * (1 + (z i)^2) = 1 := by rw [hz2, ← add_assoc]; exact hn i
  have ht1 (i : I) : t i ≤ 1 := by
    nlinarith only [hunit i, sq_nonneg (t i * z i), sq_nonneg (t i - 1)]
  have hcap := hc t z ⟨ht, hz, hunit, Pivot.magnitude_row ht hz hz2 hx hy⟩
  have hsq (i : I) : (x i)^2 + (y i)^2 ≤ (g i)^2 := by
    rw [← hz2]
    exact pow_le_pow_left (hz i) (hcap i) 2
  have hpsd (u : I → ℝ) : 0 ≤ energy eisD (fun _ => 1) g (eisA l) (eisB l) u := by
    by_cases h : u = 0
    · subst u
      simp [energy, residual, applyRow]
    · exact (he u h).le
  exact semidefinite_exclusion d_pos (b_nonneg (le_trans (by norm_num) hl))
    (fun _ => one_pos) hg hb hpsd ht ht1 hn hsq hx hy

#print axioms interval_success
#print axioms residual_success
#print axioms separation
#print axioms complex_exclusion
end
end Gap.Separation
