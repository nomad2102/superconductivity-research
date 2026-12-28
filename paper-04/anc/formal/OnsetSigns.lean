import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

/- One coefficient sign change as in Table 1. Multiplication by x^(-m)
   gives a strictly decreasing function on the positive half-line.
   Cross multiplication below avoids any division at zero. -/
namespace Onset
open Finset Set
noncomputable section
set_option autoImplicit false

def powers (n : ℕ) (c : ℕ → ℝ) (x : ℝ) := ∑ i ∈ range (n+1), c i * x^i

theorem one_change {n m : ℕ} {c : ℕ → ℝ} (hm : 0 < m) (hmn : m ≤ n)
    (hpos : ∀ i, i < m → 0 < c i) (hneg : ∀ i, m ≤ i → i ≤ n → c i < 0)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    powers n c y * x^m < powers n c x * y^m := by
  have hy := hx.trans hxy
  unfold powers
  rw [sum_mul, sum_mul]
  apply Finset.sum_lt_sum
  · intro i hi
    rw [mul_assoc, mul_assoc]
    by_cases h : i < m
    · apply mul_le_mul_of_nonneg_left _ (hpos i h).le
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h.le
      rw [hj, pow_add, pow_add, ← mul_assoc, ← mul_assoc, mul_comm (y^i)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left hx.le hxy.le j)
        (mul_nonneg (pow_nonneg hx.le i) (pow_nonneg hy.le i))
    · have hmi := Nat.le_of_not_lt h
      apply mul_le_mul_of_nonpos_left _ (hneg i hmi (Nat.lt_succ_iff.mp (mem_range.mp hi))).le
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hmi
      rw [hj, pow_add, pow_add, mul_right_comm, mul_right_comm (y^m), mul_comm (y^m)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left hx.le hxy.le j)
        (mul_nonneg (pow_nonneg hx.le m) (pow_nonneg hy.le m))
  · refine ⟨0, mem_range.mpr ((hm.trans_le hmn).trans (Nat.lt_succ_self _)), ?_⟩
    simp only [pow_zero, mul_one]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left hxy hx.le hm.ne') (hpos 0 hm)

theorem one_change_root {n m : ℕ} {c : ℕ → ℝ} (hm : 0 < m) (hmn : m ≤ n)
    (hpos : ∀ i, i < m → 0 < c i) (hneg : ∀ i, m ≤ i → i ≤ n → c i < 0)
    {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    (hL : 0 < powers n c lo) (hU : powers n c hi < 0) :
    ∃ r : ℝ, lo < r ∧ r < hi ∧ powers n c r = 0 ∧
      (∀ x, 0 ≤ x → x < r → 0 < powers n c x) ∧ (∀ x, r < x → powers n c x < 0) := by
  have hcont : Continuous (powers n c) := continuous_finset_sum _ fun i _ =>
    continuous_const.mul (continuous_id.pow i)
  obtain ⟨r, ⟨hrl, hru⟩, hr⟩ := intermediate_value_Icc' hlt.le hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (powers n c hi) (powers n c lo) from ⟨hU.le, hL.le⟩)
  have hrp := hlo.trans_le hrl
  refine ⟨r, hrl.lt_of_ne (fun he => hL.ne (by rw [he,hr])),
    hru.lt_of_ne (fun he => hU.ne (by rw [← he,hr])), hr, ?_, ?_⟩
  · intro x hx hxr
    rcases hx.eq_or_lt with rfl | hx
    · have he : powers n c 0 = c 0 := by
        unfold powers
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi
          rw [zero_pow hi, mul_zero]
        · simp
      rw [he]
      exact hpos 0 hm
    have h := one_change hm hmn hpos hneg hx hxr
    rw [hr, zero_mul, ← zero_mul (r^m)] at h
    exact lt_of_mul_lt_mul_right h (pow_nonneg hrp.le _)
  · intro x hrx
    have h := one_change hm hmn hpos hneg hrp hrx
    rw [hr, zero_mul, ← zero_mul (r^m)] at h
    exact lt_of_mul_lt_mul_right h (pow_nonneg hrp.le _)

#print axioms one_change
#print axioms one_change_root
end
end Onset
