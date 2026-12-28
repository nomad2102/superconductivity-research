import Onset
import Mathlib.Tactic.FieldSimp

/- Finite Einstein model for the rows of Table 1. The summation window
   depends only on the column. The common scale works for all n ≤ 32. -/
namespace Gap.Cutoff
open Finset Matrix Polynomial Onset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {n : ℕ}

def d (i : Fin n) : ℝ := 2 * (i.val : ℝ) + 1

def A (c : ℕ) (l : ℝ) (i j : Fin n) : ℝ :=
  eisLag l (i.val - j.val + (j.val - i.val)) + eisLag l (i.val + j.val + 1)
    - if j.val < c then 2 / 5 else 0

def B (l : ℝ) (i j : Fin n) : ℝ :=
  eisLag l (i.val - j.val + (j.val - i.val)) - eisLag l (i.val + j.val + 1)

def M (n c : ℕ) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then d i + ∑ k, B x i k else 0) - A c x i j

def S : ℕ := 351463044472499712684955643976486224808559242198673032493053104021810186327735097557216737000

def lag (k : ℕ) : ℤ := ↑(4 * S / (4 + k^2) : ℕ)

def near (i j : ℕ) : ℤ := lag (i-j + (j-i))
def far (i j : ℕ) : ℤ := lag (i+j+1)

def base (c : ℕ) : Entries := fun i j =>
  (if i = j then ↑(S * (2*i + 1)) else 0) + if j < c then ↑(2*S / 5) else 0

def slope (n : ℕ) : Entries := fun i j =>
  (if i = j then sumTo (fun k => near i k - far i k) n else 0) - (near i j + far i j)

private theorem scale_lag (x : ℝ) (k : ℕ) (hk : k < 64) :
    (S : ℝ) * eisLag x k = x * lag k := by
  have he : ∀ i : Fin 64, (4 + (i.val : ℤ)^2) * lag i = 4 * (S : ℤ) := by decide
  have hr : (4 + (k : ℝ)^2) * lag k = 4 * (S : ℝ) := by exact_mod_cast he ⟨k,hk⟩
  rw [eisLag, ← mul_div_assoc, div_eq_iff (by positivity)]
  calc
    _ = x * (4 * (S : ℝ)) := by ring
    _ = _ := by rw [← hr]; ring

theorem scale_near (hn : n ≤ 32) (x : ℝ) (i j : Fin n) :
    (S : ℝ) * eisLag x (i.val - j.val + (j.val - i.val)) = x * near i j :=
  scale_lag x _ (by omega)

theorem scale_far (hn : n ≤ 32) (x : ℝ) (i j : Fin n) :
    (S : ℝ) * eisLag x (i.val + j.val + 1) = x * far i j :=
  scale_lag x _ (by omega)

private theorem scale_sum (hn : n ≤ 32) (x : ℝ) (i : Fin n) :
    (S : ℝ) * (∑ k, B x i k) =
    x * ↑(sumTo (fun k => near i k - far i k) n) := by
  rw [sumTo_eq, ← Fin.sum_univ_eq_sum_range, Int.cast_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [B, mul_sub, scale_near hn, scale_far hn, Int.cast_sub, mul_sub]

theorem scale_pencil (hn : n ≤ 32) (c : ℕ) (x : ℝ) :
    (S : ℝ) • M n c x =
      Matrix.of fun i j : Fin n => (base c i j : ℝ) + x * slope n i j := by
  have hc : ((2*S / 5 : ℕ) : ℝ) = (S : ℝ) * (2/5) := by norm_num [S]
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, M, of_apply, of_apply, A, mul_sub, mul_sub, mul_add,
    scale_near hn, scale_far hn]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, mul_add, scale_sum hn]
    by_cases h : i.val < c <;>
      simp only [base, slope, d, h, if_true, if_false, Int.cast_add, Int.cast_sub,
        Int.cast_natCast, Int.cast_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat, hc] <;> push_cast <;> ring
  · have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
    by_cases hj : j.val < c <;>
      simp only [base, slope, h, hn, hj, if_true, if_false, Int.cast_add, Int.cast_sub,
        Int.cast_natCast, Int.cast_zero, hc] <;> ring

theorem determinant_formula (hn : n ≤ 32) {c : ℕ} {coeff : ℕ → ℤ}
    (ordinary_identity : pencil n (base c) (slope n) = poly n coeff) (x : ℝ) :
    (S : ℝ)^n * (M n c x).det = powers n (fun i => (coeff i : ℝ)) x := by
  have h := congrArg (eval₂ (Int.castRingHom ℝ) x) ordinary_identity
  rw [pencil_eval, poly_eval] at h
  have cast_eq (k : ℤ) : (Int.castRingHom ℝ) k = (k : ℝ) := rfl
  simp only [cast_eq] at h
  have hs := det_smul (M n c x) (S : ℝ)
  rw [Fintype.card_fin] at hs
  unfold powers
  rw [← h]
  exact hs.symm.trans (congrArg Matrix.det (scale_pencil hn c x))

#print axioms determinant_formula
end
end Gap.Cutoff



