import OnsetInterp
import Mathlib.Data.Real.Basic

/- Closed intervals with integer endpoints. No rounding is needed,
   since all interval expressions in the branch calculation are polynomial. -/
namespace Onset.Branch
open Finset
set_option autoImplicit false

abbrev Box := ℤ × ℤ
def fixed (k : ℤ) : Box := (k,k)
def plus (a b : Box) : Box := (a.1 + b.1, a.2 + b.2)
def minus (a b : Box) : Box := (a.1 - b.2, a.2 - b.1)
def times (a b : Box) : Box :=
  (min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2)),
   max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2)))
def total (f : ℕ → Box) : Box :=
  (sumTo (fun i => (f i).1) 8, sumTo (fun i => (f i).2) 8)
def Holds (a : Box) (x : ℝ) := (a.1 : ℝ) ≤ x ∧ x ≤ a.2

theorem fixed_ok (k : ℤ) : Holds (fixed k) k := ⟨le_rfl, le_rfl⟩

variable {a b c : Box} {x y : ℝ}

theorem Holds.add (ha : Holds a x) (hb : Holds b y) : Holds (plus a b) (x+y) := by
  simp only [Holds, plus, Int.cast_add]
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

theorem Holds.sub (ha : Holds a x) (hb : Holds b y) : Holds (minus a b) (x-y) := by
  simp only [Holds, minus, Int.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1⟩

private theorem linear (ha : Holds a x) (hl : Holds c ((a.1 : ℝ) * y))
    (hu : Holds c ((a.2 : ℝ) * y)) : Holds c (x * y) := by
  rcases le_total 0 y with h | h
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right ha.1 h),
      (mul_le_mul_of_nonneg_right ha.2 h).trans hu.2⟩
  · exact ⟨hu.1.trans (mul_le_mul_of_nonpos_right ha.2 h),
      (mul_le_mul_of_nonpos_right ha.1 h).trans hl.2⟩

theorem Holds.mul (ha : Holds a x) (hb : Holds b y) : Holds (times a b) (x*y) := by
  apply linear ha <;> rw [mul_comm] <;> apply linear hb <;> rw [mul_comm] <;>
    simp only [Holds, times, Int.cast_min, Int.cast_max, Int.cast_mul] <;>
    constructor <;> first
      | exact (min_le_left _ _).trans (min_le_left _ _)
      | exact (min_le_left _ _).trans (min_le_right _ _)
      | exact (min_le_right _ _).trans (min_le_left _ _)
      | exact (min_le_right _ _).trans (min_le_right _ _)
      | exact (le_max_left _ _).trans (le_max_left _ _)
      | exact (le_max_left _ _).trans (le_max_right _ _)
      | exact (le_max_right _ _).trans (le_max_left _ _)
      | exact (le_max_right _ _).trans (le_max_right _ _)

theorem total_ok {f : ℕ → Box} {g : Fin 8 → ℝ} (h : ∀ i : Fin 8, Holds (f i) (g i)) :
    Holds (total f) (∑ i, g i) := by
  simp only [Holds, total, sumTo_eq, ← Fin.sum_univ_eq_sum_range, Int.cast_sum]
  exact ⟨sum_le_sum (fun i _ => (h i).1), sum_le_sum (fun i _ => (h i).2)⟩

#print axioms Holds.mul
#print axioms total_ok
end Onset.Branch
