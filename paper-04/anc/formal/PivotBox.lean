import Pivot

/- One enclosure update for the complex gap, followed by an estimate
   at the distinguished coordinate. All inputs can be checked by squaring. -/
namespace Gap
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {ι : Type*} [Fintype ι] {d x y m t U V W : ι → ℝ}
    {A B : ι → ι → ℝ} {k : ι} {g : ℝ}

namespace Pivot

lemma dot_bound {x y a b m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hu : m^2 = x^2 + y^2) (hv : n^2 = a^2 + b^2) :
    |x*a + y*b| ≤ m*n := by
  have hid : (x*a + y*b)^2 + (x*b - y*a)^2 = (m*n)^2 := by
    rw [mul_pow, hu, hv]
    ring
  by_contra! h
  nlinarith only [hid, h, mul_nonneg hm hn, sq_abs (x*a + y*b), sq_nonneg (x*b - y*a)]

/-- Project both component equations onto their own row direction. -/
lemma magnitude_row (ht : ∀ i, 0 < t i) (hm : ∀ i, 0 ≤ m i)
    (hm2 : ∀ i, (m i)^2 = (x i)^2 + (y i)^2)
    (hx : ∀ i, (d i + applyRow B t i) * x i = applyRow A (fun j => t j * x j) i)
    (hy : ∀ i, (d i + applyRow B t i) * y i = applyRow A (fun j => t j * y j) i)
    (i : ι) : (d i + applyRow B t i) * m i ≤ ∑ j, |A i j| * (t j * m j) := by
  rcases (hm i).eq_or_lt with hi | hi
  · rw [← hi, mul_zero]
    exact sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (mul_nonneg (ht j).le (hm j))
  apply (mul_le_mul_iff_of_pos_right hi).mp
  calc
    _ = ((d i + applyRow B t i) * x i) * x i +
        ((d i + applyRow B t i) * y i) * y i := by
      rw [mul_assoc, ← sq, hm2]
      ring
    _ = ∑ j, A i j * (t j * (x i * x j + y i * y j)) := by
      rw [hx, hy]
      unfold applyRow
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro j _
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (ht j)]
      have hb := dot_bound (hm i) (hm j) (hm2 i) (hm2 j)
      calc
        _ ≤ |A i j| * (t j * (m i * m j)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hb (ht j).le) (abs_nonneg _)
        _ = _ := by ring

/-- Transfer an upper bound on magnitude to a lower bound on t and
    an upper bound on the normalized magnitude, with outward rounding. -/
lemma box_transfer {t m U V W : ℝ} (ht : 0 < t) (hm : 0 ≤ m)
    (hn : t^2 * (1 + m^2) = 1) (hu : m ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W)
    (hv2 : V^2 * (1 + U^2) ≤ 1) (hw2 : U^2 ≤ W^2 * (1 + U^2)) :
    V ≤ t ∧ t * m ≤ W := by
  have hmU := pow_le_pow_left hm hu 2
  constructor
  · have hs : V^2 ≤ t^2 := by
      apply (mul_le_mul_iff_of_pos_right (show 0 < 1 + m^2 by positivity)).mp
      rw [hn]
      exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmU) (sq_nonneg V)) hv2
    by_contra! h
    nlinarith only [ht, hv, hs, h]
  · have hs : (t * m)^2 ≤ W^2 := by
      apply (mul_le_mul_iff_of_pos_right (show 0 < 1 + U^2 by positivity)).mp
      refine le_trans ?_ hw2
      linarith only [mul_le_mul_of_nonneg_left hmU (sq_nonneg t),
        congrArg (fun a : ℝ => a * U^2) hn]
    by_contra! h
    nlinarith only [hw, hs, h]

end Pivot

/-- A first row budget controls all magnitudes. Use the resulting box
    to sharpen the bound in the distinguished row. -/
theorem pivot_box
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1)
    (hm : ∀ i, 0 ≤ m i) (hm2 : ∀ i, (m i)^2 = (x i)^2 + (y i)^2)
    (hunit : ∀ i, (t i)^2 * (1 + (m i)^2) = 1)
    (hx : ∀ i, (d i + applyRow B t i) * x i = applyRow A (fun j => t j * x j) i)
    (hy : ∀ i, (d i + applyRow B t i) * y i = applyRow A (fun j => t j * y j) i)
    (hu : ∀ i, (∑ j, |A i j|) ≤ d i * U i)
    (hv : ∀ i, 0 ≤ V i) (hw : ∀ i, 0 ≤ W i)
    (hv2 : ∀ i, (V i)^2 * (1 + (U i)^2) ≤ 1)
    (hw2 : ∀ i, (U i)^2 ≤ (W i)^2 * (1 + (U i)^2))
    (hg : (∑ j, |A k j| * W j) ≤ (d k + applyRow B V k) * g) :
    m k ≤ g ∧ ∀ i, V i ≤ t i := by
  have row := Pivot.magnitude_row ht hm hm2 hx hy
  have htm (i : ι) : t i * m i ≤ 1 := by
    nlinarith only [hunit i, sq_nonneg (t i), ht1 i, sq_nonneg (t i * m i - 1)]
  have hU (i : ι) : m i ≤ U i := by
    apply (mul_le_mul_iff_of_pos_left (hd i)).mp
    have hmass : 0 ≤ applyRow B t i := sum_nonneg fun j _ => mul_nonneg (hB i j) (ht j).le
    calc
      _ ≤ (d i + applyRow B t i) * m i :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hmass) (hm i)
      _ ≤ ∑ j, |A i j| * (t j * m j) := row i
      _ ≤ ∑ j, |A i j| := sum_le_sum fun j _ =>
        mul_le_of_le_one_right (abs_nonneg _) (htm j)
      _ ≤ _ := hu i
  have hb (i : ι) := Pivot.box_transfer (ht i) (hm i) (hunit i) (hU i)
    (hv i) (hw i) (hv2 i) (hw2 i)
  refine ⟨?_, fun i => (hb i).1⟩
  have hB0 : 0 ≤ applyRow B V k := sum_nonneg fun j _ => mul_nonneg (hB k j) (hv j)
  have hBt : applyRow B V k ≤ applyRow B t k :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j).1 (hB k j)
  apply (mul_le_mul_iff_of_pos_left (add_pos_of_pos_of_nonneg (hd k) hB0)).mp
  calc
    _ ≤ (d k + applyRow B t k) * m k :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hBt) (hm k)
    _ ≤ ∑ j, |A k j| * (t j * m j) := row k
    _ ≤ ∑ j, |A k j| * W j := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hb j).2 (abs_nonneg _)
    _ ≤ _ := hg

#print axioms Pivot.magnitude_row
#print axioms Pivot.box_transfer
#print axioms pivot_box

end
end Gap
