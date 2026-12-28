import OnsetMatrix
import OnsetTransformData
import Mathlib.Tactic.FieldSimp

/- Paper coordinates: z = (x - 1.13) / (2 - x). -/
namespace Onset
open Matrix Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

private theorem scaled_entry (x : ℝ) (i j : Fin 8) :
    (scale : ℝ) * eisM x i j = base i j + x * slope i j :=
  congrArg (fun A : Matrix (Fin 8) (Fin 8) ℝ => A i j) (scale_pencil x)

private theorem scaled_det (z : ℝ) :
    (100 * (scale : ℝ))^8 * (eisM (113/100) + z • eisM 2).det =
    powers 8 (fun i => (coeffZ i : ℝ)) z := by
  have h := congrArg (eval₂ (Int.castRingHom ℝ) z) transformed_identity
  rw [pencil_eval, poly_eval] at h
  have cast_eq (k : ℤ) : (Int.castRingHom ℝ) k = (k : ℝ) := rfl
  simp only [cast_eq] at h
  have he : (100 * (scale : ℝ)) • (eisM (113/100) + z • eisM 2) =
      Matrix.of fun i j : Fin 8 => (atLeft i j : ℝ) + z * atRight i j := by
    ext i j
    rw [smul_apply, smul_eq_mul, add_apply, smul_apply, smul_eq_mul, of_apply,
      mul_assoc, mul_add, mul_left_comm (scale : ℝ) z, scaled_entry, scaled_entry]
    unfold atLeft atRight
    push_cast
    ring
  have hs := det_smul (eisM (113/100) + z • eisM 2) (100 * (scale : ℝ))
  rw [Fintype.card_fin] at hs
  unfold powers
  rw [← h]
  exact hs.symm.trans (congrArg Matrix.det he)

/-- Exact identity with the transformed determinant and its integer-scaled coefficients. -/
theorem transformed_formula (z : ℝ) (hz : 0 ≤ z) :
    (1+z)^8 * (eisM ((113/100 + 2*z)/(1+z))).det =
      (eisM (113/100) + z • eisM 2).det ∧
    (100 * (scale : ℝ))^8 * (eisM (113/100) + z • eisM 2).det =
      powers 8 (fun i => (coeffZ i : ℝ)) z := by
  refine ⟨?_, scaled_det z⟩
  have h : (1+z) • eisM ((113/100 + 2*z)/(1+z)) = eisM (113/100) + z • eisM 2 := by
    ext i j
    apply mul_left_cancel₀ (show (scale : ℝ) ≠ 0 by norm_num [scale])
    rw [smul_apply, smul_eq_mul, add_apply, smul_apply, smul_eq_mul,
      mul_left_comm (scale : ℝ) (1+z), mul_add (scale : ℝ), mul_left_comm (scale : ℝ) z,
      scaled_entry, scaled_entry, scaled_entry]
    field_simp
    ring
  have hs := det_smul (eisM ((113/100 + 2*z)/(1+z))) (1+z)
  rw [Fintype.card_fin] at hs
  exact hs.symm.trans (congrArg Matrix.det h)

theorem transformed_signs :
    0 < coeffZ 0 ∧ ∀ i : Fin 9, 0 < i.val → coeffZ i < 0 := by decide

theorem transformed_decreasing :
    StrictAntiOn (fun z => (eisM (113/100) + z • eisM 2).det) (Set.Ici (0 : ℝ)) := by
  intro x hx y _ hxy
  change 0 ≤ x at hx
  apply lt_of_mul_lt_mul_left _ (by positivity : (0 : ℝ) ≤ (100 * (scale : ℝ))^8)
  rw [scaled_det, scaled_det]
  apply Finset.sum_lt_sum
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · simp
    have hn : (coeffZ i : ℝ) < 0 := by
      exact_mod_cast transformed_signs.2 ⟨i, Finset.mem_range.mp hi⟩ hi'
    exact mul_le_mul_of_nonpos_left (pow_le_pow_left hx hxy.le i) hn.le
  · refine ⟨1, Finset.mem_range.mpr (by decide), ?_⟩
    rw [pow_one, pow_one]
    apply mul_lt_mul_of_neg_left hxy
    change (coeffZ 1 : ℝ) < 0
    exact_mod_cast (show coeffZ 1 < 0 by decide)

#print axioms transformed_formula
#print axioms transformed_signs
#print axioms transformed_decreasing
end
end Onset
