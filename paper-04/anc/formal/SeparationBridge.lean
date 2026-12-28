import Gap
import SeparationData

/- Exact normalization of the integer certificates. The only divisions
   in the lag table are exact at all sixteen possible lag indices. -/
namespace Gap.Separation
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def point (n : ℕ) : ℝ := n / 50000
def vec (x : I → ℤ) (i : I) : ℝ := x i

lemma cast_lag (n k : ℕ) (hk : k < 16) :
    (lag n k : ℝ) = (common : ℝ) * eisLag (point n) k := by
  have h : ∀ j : Fin 16, (den / (4 + j.val^2)) * (4 + j.val^2) = den := by decide
  have hd : (↑(den / (4 + k^2) : ℕ) : ℝ) * (4 + (k : ℝ)^2) = den := by
    exact_mod_cast h ⟨k, hk⟩
  unfold lag common eisLag point
  have hc (x : ℕ) : (Int.ofNat x : ℝ) = x := Int.cast_natCast x
  rw [hc]
  push_cast
  rw [← mul_div_assoc, eq_div_iff (by positivity)]
  have hh := congrArg (fun z : ℝ => 4 * n * z) hd
  dsimp only at hh
  linarith only [hh]

lemma cast_a (n : ℕ) (i j : I) :
    (a n i j : ℝ) = (common : ℝ) * eisA (point n) i j := by
  unfold a eisA
  rw [Int.cast_sub, Int.cast_add, cast_lag n _ (by omega), cast_lag n _ (by omega)]
  split_ifs <;> unfold common <;> push_cast <;> ring

lemma cast_b (n : ℕ) (i j : I) :
    (b n i j : ℝ) = (common : ℝ) * eisB (point n) i j := by
  unfold b eisB
  rw [Int.cast_sub, cast_lag n _ (by omega), cast_lag n _ (by omega), mul_sub]

lemma cast_mass (n : ℕ) (i : I) :
    (mass n i : ℝ) = (common : ℝ) * diag eisD (eisB (point n)) i := by
  unfold mass diag eisD
  rw [Int.cast_add, sum8_cast, mul_add (common : ℝ), mul_sum]
  simp only [cast_b]
  push_cast
  ring

lemma cast_mulRow (n : ℕ) (x : I → ℤ) (i : I) :
    (mulRow n x i : ℝ) = (common : ℝ) * applyRow (eisA (point n)) (vec x) i := by
  unfold mulRow applyRow
  rw [sum8_cast, mul_sum]
  simp only [Int.cast_mul, cast_a, vec, mul_assoc]

lemma common_pos : 0 < (common : ℝ) := by norm_num [common, den]

theorem q_endpoint {n : ℕ} {i : I}
    (h : mass n i * q i + 98 * common < mulRow n q i) :
    residual eisD (eisA (point n)) (eisB (point n)) (vec q) i < -98 := by
  have hh := (Int.cast_lt (R := ℝ)).mpr h
  rw [Int.cast_add, Int.cast_mul, cast_mass, Int.cast_mul, cast_mulRow] at hh
  norm_num only [Int.cast_ofNat] at hh
  apply (mul_lt_mul_iff_of_pos_left common_pos).mp
  unfold residual
  change _ * (_ * (q i : ℝ) - _) < _
  linarith only [hh]

def excess (x y : ℝ) (i k : I) :=
  eisA x i k * applyRow (eisA y) (vec (test i)) k -
    (floorEntry i k : ℝ) * diag eisD (eisB x) i * diag eisD (eisB y) k

lemma cast_diff (n m : ℕ) (i k : I) :
    (diff n m i k : ℝ) = (common : ℝ)^2 * excess (point n) (point m) i k := by
  unfold diff excess
  simp only [Int.cast_sub, Int.cast_mul, cast_a, cast_mulRow, cast_mass]
  ring

theorem mixed_real (i k : I) :
    0 ≤ excess (point left) (point left) i k ∧
    0 ≤ excess (point right) (point right) i k ∧
    0 ≤ excess (point left) (point right) i k + excess (point right) (point left) i k := by
  obtain ⟨h, h', h''⟩ := mixed i k
  have hp := sq_pos_of_pos common_pos
  have ht : (0 : ℝ) ≤ diff left left i k := by exact_mod_cast h
  have ht' : (0 : ℝ) ≤ diff right right i k := by exact_mod_cast h'
  have ht'' : (0 : ℝ) ≤ (diff left right i k : ℝ) + diff right left i k := by exact_mod_cast h''
  rw [cast_diff] at ht ht'
  rw [cast_diff, cast_diff, ← mul_add] at ht''
  exact ⟨nonneg_of_mul_nonneg_right ht hp, nonneg_of_mul_nonneg_right ht' hp,
    nonneg_of_mul_nonneg_right ht'' hp⟩

#print axioms q_endpoint
#print axioms mixed_real
end
end Gap.Separation

