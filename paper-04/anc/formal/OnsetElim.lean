import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/- Integer Gaussian elimination without division. Each step multiplies the
   nonpivot rows by the pivot and then clears the first column. The two
   accumulators keep track of the determinant factors. -/
namespace Onset
open Matrix Finset
set_option autoImplicit false

abbrev Entries := ℕ → ℕ → ℤ

def squareMat (n : ℕ) (A : Entries) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => A i.val j.val

def shrink (A : Entries) : Entries :=
  fun i j => A 0 0 * A (i+1) (j+1) - A (i+1) 0 * A 0 (j+1)

def checkDet : ℕ → Entries → ℤ → ℤ → Bool
  | 0, _, u, v => u == v
  | n+1, A, u, v =>
    A 0 0 != 0 && checkDet n (shrink A) (u * A 0 0) (v * A 0 0 ^ n)

theorem reduction (n : ℕ) (A : Entries) :
    A 0 0 * (squareMat n (shrink A)).det = A 0 0 ^ n * (squareMat (n+1) A).det := by
  let M := squareMat (n+1) A
  let s : Fin (n+1) → ℤ := fun i => if i = 0 then 1 else A 0 0
  let c : Fin (n+1) → ℤ := fun i => if i = 0 then 0 else - M i 0
  let B := Matrix.of fun i j => s i * M i j
  let N := Matrix.of fun i j => B i j + c i * B 0 j
  have hNB : N.det = B.det :=
    det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun i j => rfl)
  have hB : B.det = A 0 0 ^ n * M.det := by
    change (Matrix.of fun i j => s i * M i j).det = _
    rw [det_mul_column, Fin.prod_univ_succ]
    simp [s, Fin.succ_ne_zero]
  have hN : N.det = A 0 0 * (squareMat n (shrink A)).det := by
    have he : N.submatrix (0 : Fin (n+1)).succAbove Fin.succ = squareMat n (shrink A) := by
      ext i j
      simp [N, B, s, c, M, squareMat, shrink, Fin.succ_ne_zero, sub_eq_add_neg, Fin.zero_succAbove]
    have h0 (i : Fin n) : N i.succ 0 = 0 := by
      simp [N, B, s, c, M, squareMat, Fin.succ_ne_zero, mul_comm]
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    simp only [h0, Fin.val_zero, pow_zero, one_mul, he,
      mul_zero, zero_mul, sum_const_zero, add_zero]
    simp [N, B, s, c, M, squareMat]
  exact hN.symm.trans (hNB.trans hB)

theorem checkDet_ok {n : ℕ} {A : Entries} {u v : ℤ}
    (h : checkDet n A u v = true) : u * (squareMat n A).det = v := by
  induction n generalizing A u v with
  | zero => simpa [checkDet] using h
  | succ n ih =>
    simp only [checkDet, Bool.and_eq_true, bne_iff_ne] at h
    have h' := ih h.2
    rw [mul_assoc, reduction, ← mul_assoc, mul_comm u, mul_assoc, mul_comm v] at h'
    exact mul_left_cancel₀ (pow_ne_zero n h.1) h'

#print axioms checkDet_ok
end Onset
