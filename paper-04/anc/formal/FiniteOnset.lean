import Eight
import PivotSpin

/- Theorem 1. All parameters and the two sides of the classification
   are here. The existence proof works entirely in the stated finite model. -/
namespace Gap
open Separation (I vec)
open SpinBounds
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

theorem tail_solution {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 2) : TailPath l := by
  have h := all_valid hl hu
  obtain ⟨y,hY,hk,h0,hV,he⟩ :=
    continuous_tail (k := (0 : I)) (d := eisD) (A := eisA l) (B := eisB l)
      (r := vec R) (V := Window.val V) d_pos h.normal r_pos v_nonneg v_zero
      (fun i _ => lower h i) (contraction_bound h)
  exact ⟨y,hY,hk,h0,hV,fun x i hi => sub_eq_zero.mpr (he x i hi)⟩

theorem finite_onset :
    ∃ r : ℝ, 11562336601/10000000000 < r ∧ r < 11562336602/10000000000 ∧
      (Onset.eisM r).det = 0 ∧
      (∀ l, 0 ≤ l → (Onset.eisM l).det = 0 → l = r) ∧
      (∀ l, 0 ≤ l → l ≤ r → ∀ x y, eight l x y → x = 0 ∧ y = 0) ∧
      (∀ l, r < l → l ≤ 2 →
        ∃ y : I → ℝ, 0 < y 0 ∧ eight l y 0 ∧ eight l (-y) 0) := by
  obtain ⟨r,hlo,hhi,he,huniq,hl,hu⟩ := unique_bracket
  exact ⟨r,hlo,hhi,he,huniq,hl,fun l h h2 =>
    hu l h h2 (tail_solution (by linarith only [h,hlo]) h2)⟩

#print axioms tail_solution
#print axioms finite_onset
end
end Gap
