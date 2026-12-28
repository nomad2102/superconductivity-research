import OnsetSolver
import OnsetMatrix

namespace Onset.Branch
open Matrix Finset Gap
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def slopeAt (ξ z : Vect) : ℝ :=
  ∑ i, ∑ j, z i * (eisM 1 i j - eisM 0 i j) * ξ j

def cubicAt (l : ℝ) (ξ z : Vect) : ℝ :=
  (∑ i, z i * ξ i * ((eisD i + ∑ j, eisB l i j) * (ξ i)^2 -
    ∑ j, eisB l i j * (ξ j)^2)) / 2

private theorem entry (l : ℝ) (i j : I) :
    (scale : ℝ) * eisM l i j = base i j + l * slope i j :=
  congrArg (fun A : Mat => A i j) (scale_pencil l)

variable {l : ℝ} {ξ z : Vect}

theorem M_ok (hl : Holds coupling ((T : ℝ) * l)) (i j : I) :
    Holds (M i j) ((U : ℝ) * eisM l i j) := by
  have h := (fixed_ok (T * base i j)).add (hl.mul (fixed_ok (slope i j)))
  unfold U
  rw [Int.cast_mul, Int.cast_natCast, mul_assoc, entry, mul_add, ← mul_assoc]
  rw [Int.cast_mul] at h
  exact h

theorem B_ok (hl : Holds coupling ((T : ℝ) * l)) (i j : I) :
    Holds (B i j) ((U : ℝ) * eisB l i j) := by
  have h := hl.mul (fixed_ok (near i j - far i j))
  unfold U
  rw [Int.cast_mul, Int.cast_natCast, mul_assoc, eisB, mul_sub (scale : ℝ),
      scale_near, scale_far, ← mul_sub, ← mul_assoc]
  rw [Int.cast_sub] at h
  exact h

theorem D_ok (hl : Holds coupling ((T : ℝ) * l)) (i : I) :
    Holds (D i) ((U : ℝ) * (eisD i + ∑ j, eisB l i j)) := by
  rw [mul_add, mul_sum]
  apply Holds.add
  · have he := fixed_ok (U * (2 * (i.val : ℤ) + 1))
    push_cast at he
    exact he
  · exact total_ok (B_ok hl i)

theorem slope_ok (hx : ∀ j : I, Holds (band X R j) ((V : ℝ) * ξ j))
    (hz : ∀ i : I, Holds (band Z P i) ((V : ℝ) * z i)) :
    Holds slopeBox ((slopeDen : ℝ) * slopeAt ξ z) := by
  unfold slopeAt
  rw [mul_sum]
  apply total_ok
  intro i
  rw [mul_sum]
  apply total_ok
  intro j
  have he : (slope i j : ℝ) = scale * (eisM 1 i j - eisM 0 i j) := by
    rw [mul_sub, entry, entry]; ring
  have h := ((hz i).mul (fixed_ok (slope i j))).mul (hx j)
  rw [he] at h
  convert h using 1
  unfold slopeDen
  push_cast
  ring

theorem cubic_ok (hl : Holds coupling ((T : ℝ) * l))
    (hx : ∀ j : I, Holds (band X R j) ((V : ℝ) * ξ j))
    (hz : ∀ i : I, Holds (band Z P i) ((V : ℝ) * z i)) :
    Holds cubicBox ((cubicDen : ℝ) * cubicAt l ξ z) := by
  unfold cubicAt
  rw [← mul_div_assoc, mul_sum, sum_div]
  apply total_ok
  intro i
  have hB : Holds (total fun j => times (times (B i j) (band X R j)) (band X R j))
      (∑ j, ((U : ℝ) * eisB l i j) * (V * ξ j) * (V * ξ j)) :=
    total_ok fun j => ((B_ok hl i j).mul (hx j)).mul (hx j)
  have hb : (∑ j, ((U : ℝ) * eisB l i j) * (V * ξ j) * (V * ξ j)) =
      (U : ℝ) * V^2 * ∑ j, eisB l i j * (ξ j)^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hb] at hB
  have h := ((hz i).mul (hx i)).mul ((((D_ok hl i).mul (hx i)).mul (hx i)).sub hB)
  convert h using 1
  unfold cubicDen
  push_cast
  ring

theorem unscale {a : Box} {d p q : ℤ} {x : ℝ} (hd : 0 < d)
    (hb : p * d ≤ a.1 * V ∧ a.2 * V ≤ q * d) (hx : Holds a ((d : ℝ)*x)) :
    (p : ℝ) / V ≤ x ∧ x ≤ (q : ℝ) / V := by
  have hv : (0 : ℝ) < V := by norm_num [V]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hv, le_div_iff₀ hv]
  constructor
  · apply (mul_le_mul_iff_of_pos_left hd').mp
    rw [← mul_assoc, mul_comm (d : ℝ) (p : ℝ)]
    exact le_trans (by exact_mod_cast hb.1) (mul_le_mul_of_nonneg_right hx.1 hv.le)
  · apply (mul_le_mul_iff_of_pos_left hd').mp
    rw [← mul_assoc, mul_comm (d : ℝ) (q : ℝ)]
    exact le_trans (mul_le_mul_of_nonneg_right hx.2 hv.le) (by exact_mod_cast hb.2)

#print axioms M_ok
#print axioms slope_ok
#print axioms cubic_ok
end
end Onset.Branch
