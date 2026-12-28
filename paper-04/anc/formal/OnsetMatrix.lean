import Einstein
import OnsetData
import OnsetSigns
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Onset
open Gap Finset Matrix Polynomial
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

/-- Linearization of the eight-coordinate equation at zero. -/
def eisM (x : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j => (if i = j then eisD i + ∑ k, eisB x i k else 0) - eisA x i j

private theorem scale_lag (x : ℝ) (k : ℕ) (hk : k < 16) :
    (scale : ℝ) * eisLag x k = x * lag k := by
  have he : ∀ i : Fin 16, (4 + (i.val : ℤ)^2) * lag i = 4 * (scale : ℤ) := by decide
  have hr : (4 + (k : ℝ)^2) * lag k = 4 * (scale : ℝ) := by exact_mod_cast he ⟨k,hk⟩
  rw [eisLag, ← mul_div_assoc, div_eq_iff (by positivity)]
  calc
    _ = x * (4 * (scale : ℝ)) := by ring
    _ = _ := by rw [← hr]; ring

theorem scale_near (x : ℝ) (i j : Fin 8) :
    (scale : ℝ) * eisLag x (i.val - j.val + (j.val - i.val)) = x * near i j :=
  scale_lag x _ (by omega)

theorem scale_far (x : ℝ) (i j : Fin 8) :
    (scale : ℝ) * eisLag x (i.val + j.val + 1) = x * far i j :=
  scale_lag x _ (by omega)

private theorem scale_sum (x : ℝ) (i : Fin 8) :
    (scale : ℝ) * (∑ k, eisB x i k) =
    x * ↑(sumTo (fun k => near i k - far i k) 8) := by
  rw [sumTo_eq, ← Fin.sum_univ_eq_sum_range, Int.cast_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [eisB, mul_sub, scale_near, scale_far, Int.cast_sub, mul_sub]

theorem scale_pencil (x : ℝ) :
    (scale : ℝ) • eisM x =
      Matrix.of fun i j : Fin 8 => (base i j : ℝ) + x * slope i j := by
  have hc : ((2*scale / 5 : ℕ) : ℝ) = (scale : ℝ) * (2/5) := by norm_num [scale]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, eisM, of_apply, of_apply, eisA, mul_sub, mul_sub, mul_add,
    scale_near, scale_far]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, mul_add, scale_sum]
    by_cases h : i.val < 2 <;>
      simp only [base, slope, eisD, h, if_true, if_false, Int.cast_add, Int.cast_sub,
        Int.cast_natCast, Int.cast_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat, hc] <;> push_cast <;> ring
  · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
    by_cases hj : j.val < 2 <;>
      simp only [base, slope, h, hn, hj, if_true, if_false, Int.cast_add, Int.cast_sub,
        Int.cast_natCast, Int.cast_zero, hc] <;> ring

theorem determinant_formula (x : ℝ) :
    (scale : ℝ)^8 * (eisM x).det = powers 8 (fun i => (coeff i : ℝ)) x := by
  have h := congrArg (eval₂ (Int.castRingHom ℝ) x) ordinary_identity
  rw [pencil_eval, poly_eval] at h
  have cast_eq (k : ℤ) : (Int.castRingHom ℝ) k = (k : ℝ) := rfl
  simp only [cast_eq] at h
  have hs := det_smul (eisM x) (scale : ℝ)
  rw [Fintype.card_fin] at hs
  unfold powers
  rw [← h]
  exact hs.symm.trans (congrArg Matrix.det (scale_pencil x))

#print axioms determinant_formula
end
end Onset
