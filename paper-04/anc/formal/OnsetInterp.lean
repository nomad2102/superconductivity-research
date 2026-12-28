import OnsetElim
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.Algebra.Polynomial.Roots

/- An affine pencil of order n has determinant of degree at most n. Hence
   n+1 successful integer elimination checks certify an identity over ℝ
   (indeed over any commutative ring receiving the integer coefficients). -/
namespace Onset
open Matrix Finset Polynomial
set_option autoImplicit false

def sumTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => sumTo f n + f n

theorem sumTo_eq (f : ℕ → ℤ) (n : ℕ) : sumTo f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, sum_range_succ, ih]

noncomputable section

def pencil (n : ℕ) (A B : Entries) : ℤ[X] :=
  det ((X : ℤ[X]) • (squareMat n B).map C + (squareMat n A).map C)

def poly (n : ℕ) (c : ℕ → ℤ) : ℤ[X] :=
  ∑ i ∈ range (n+1), C (c i) * X^i

variable {R : Type*} [CommRing R]

theorem pencil_eval (n : ℕ) (A B : Entries) (f : ℤ →+* R) (x : R) :
    eval₂ f x (pencil n A B) =
      det (Matrix.of fun i j : Fin n => f (A i j) + x * f (B i j)) := by
  unfold pencil
  rw [← coe_eval₂RingHom, RingHom.map_det]
  congr 1
  ext
  simp only [squareMat, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, coe_eval₂RingHom, eval₂_add, eval₂_mul,
    eval₂_X, eval₂_C, add_comm]

theorem poly_eval (n : ℕ) (c : ℕ → ℤ) (f : ℤ →+* R) (x : R) :
    eval₂ f x (poly n c) = ∑ i ∈ range (n+1), f (c i) * x^i := by
  simp only [poly, eval₂_finset_sum, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]

theorem interpolate (n : ℕ) (p q : ℤ[X]) (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n)
    (h : ∀ k : ℕ, k < n+1 → eval (k : ℤ) p = eval (k : ℤ) q) : p = q := by
  rw [← sub_eq_zero]
  by_contra hne
  let e : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  have hsub : ((range (n+1)).map e).val ⊆ (p - q).roots := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_map.mp (show x ∈ (range (n+1)).map e from hx)
    rw [Polynomial.mem_roots hne, IsRoot, eval_sub]
    exact sub_eq_zero.mpr (h k (mem_range.mp hk))
  have hcard := (card_le_degree_of_subset_roots hsub).trans
    (natDegree_sub_le p q |>.trans (max_le hp hq))
  rw [card_map, card_range] at hcard
  exact Nat.not_succ_le_self n hcard

end

def checkAt (n : ℕ) (A B : Entries) (c : ℕ → ℤ) (k : ℕ) : Bool :=
  checkDet n (fun i j => A i j + k * B i j) 1 (sumTo (fun i => c i * (k : ℤ)^i) (n+1))

theorem checked_poly {n : ℕ} {A B : Entries} {c : ℕ → ℤ}
    (h : ∀ k : Fin (n+1), checkAt n A B c k = true) : pencil n A B = poly n c := by
  apply interpolate n
  · simpa [pencil] using natDegree_det_X_add_C_le (squareMat n B) (squareMat n A)
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    have hle : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    exact (natDegree_mul_le).trans (by simpa using hle)
  · intro k hk
    have hc := checkDet_ok (show checkDet n (fun i j => A i j + k * B i j) 1
      (sumTo (fun i => c i * (k : ℤ)^i) (n+1)) = true from h ⟨k,hk⟩)
    rw [one_mul, sumTo_eq] at hc
    change eval₂ (RingHom.id ℤ) _ _ = eval₂ (RingHom.id ℤ) _ _
    rw [pencil_eval, poly_eval]
    exact hc

#print axioms checked_poly
end Onset
