import Enclosure
import Dominance

/- Comparison principles for Theorem 6. A test vector may vanish off its
   support in the first two arguments. The two-step obstruction applies to
   every box containing the value of z at the zero solution. -/
namespace Gap.Separation
open Finset Bounds
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {ι : Type*} [Fintype ι]
variable {d w g q v : ι → ℝ} {A B : ι → ι → ℝ}

lemma max_ratio (hq : ∃ i, 0 < q i) (hv : ∀ i, 0 < v i) :
    ∃ i, 0 < q i ∧ ∀ j, q j ≤ (v j / v i) * q i := by
  obtain ⟨k, hk⟩ := hq
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => q j / v j) ⟨k, mem_univ k⟩
  have hp := (div_pos hk (hv k)).trans_le (hi k (mem_univ k))
  have h := mul_pos hp (hv i)
  rw [div_mul_cancel₀ _ (hv i).ne'] at h
  refine ⟨i, h, fun j => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (hv i), mul_comm (v j)]
  exact (div_le_div_iff (hv j) (hv i)).mp (hi j (mem_univ j))

theorem signed_obstruction (hq : ∀ i, 0 ≤ q i) (hne : ∃ i, 0 < q i)
    (hm : ∀ i, 0 < q i → residual d A B q i < 0)
    (hw : ∀ i, 0 < w i) :
    Dominance.basic d w A B q < 0 := by
  obtain ⟨k, hk⟩ := hne
  apply sum_neg' _ ⟨k, mem_univ k, mul_neg_of_pos_of_neg (hw k)
      (mul_neg_of_pos_of_neg hk (hm k hk))⟩
  intro i _
  rcases (hq i).eq_or_lt with h | h
  · simp [← h]
  · exact (mul_neg_of_pos_of_neg (hw i) (mul_neg_of_pos_of_neg h (hm i h))).le

/-- The unclipped sum already exceeds one at a maximizing index. -/
theorem absolute_obstruction (hd : ∀ i, 0 < d i)
    (hq : ∀ i, 0 ≤ q i) (hne : ∃ i, 0 < q i)
    (hm : ∀ i, 0 < q i → residual d A B q i < 0)
    (hv : ∀ i, 0 < v i) :
    ∃ i, 1 < ∑ j, (|A i j / d j| * (v j / v i) - B i j / d i) := by
  obtain ⟨k, hk⟩ := hne
  obtain ⟨i, hi, hmax⟩ := max_ratio (q := fun i => d i * q i)
    ⟨k, mul_pos (hd k) hk⟩ hv
  have hp : 0 < q i := pos_of_mul_pos_right hi (hd i).le
  refine ⟨i, (mul_lt_mul_iff_of_pos_right hi).mp ?_⟩
  rw [one_mul, sum_mul]
  have hrow := sub_neg.mp (hm i hp)
  unfold diag applyRow at hrow
  rw [add_mul, sum_mul] at hrow
  refine (lt_sub_iff_add_lt.mpr hrow).trans_le ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have hj := hd j
  have hi' := hd i
  calc
    A i j * q j - B i j * q i ≤ |A i j| * q j - B i j * q i :=
      sub_le_sub (mul_le_mul_of_nonneg_right (le_abs_self _) (hq j)) le_rfl
    _ = |A i j / d j| * (d j * q j) - B i j * q i := by
      rw [abs_div, abs_of_pos hj, ← mul_assoc, div_mul_cancel₀ _ hj.ne']
    _ ≤ |A i j / d j| * (v j / v i * (d i * q i)) - B i j * q i :=
      sub_le_sub (mul_le_mul_of_nonneg_left (hmax j) (abs_nonneg _)) le_rfl
    _ = _ := by
      rw [sub_mul, mul_assoc, ← mul_assoc (B i j / d i), div_mul_cancel₀ _ hi'.ne']

theorem clipped_obstruction (hd : ∀ i, 0 < d i)
    (hq : ∀ i, 0 ≤ q i) (hne : ∃ i, 0 < q i)
    (hm : ∀ i, 0 < q i → residual d A B q i < 0)
    (hv : ∀ i, 0 < v i) :
    ∃ i, 1 < ∑ j, max (|A i j / d j| * (v j / v i) - B i j / d i) 0 := by
  obtain ⟨i, hi⟩ := absolute_obstruction hd hq hne hm hv
  exact ⟨i, hi.trans_le (sum_le_sum fun _ _ => le_max_left _ _)⟩

def invD (d : ι → ℝ) (B : ι → ι → ℝ) (i : ι) := 1 / diag d B i

def lowerPair (d : ι → ℝ) (A B : ι → ι → ℝ) (i j : ι) :=
  invD d B i * |pair A (invD d B) i j|

def boxPair (A : ι → ι → ℝ) (c b : ι → ℝ) (i j : ι) :=
  (c i + b i) * (|pair A c i j| + pair (mag A) b i j)

/-- A strict lower comparison at the zero solution obstructs every
    strict upper comparison, even after replacing the box or the weights. -/
theorem two_step_obstruction [Nonempty ι] {c b : ι → ℝ}
    (hD : ∀ i, 0 < diag d B i) (hv : ∀ i, 0 < v i)
    (hl : ∀ i, v i < applyRow (lowerPair d A B) v i)
    (hbox : ∀ k, |invD d B k - c k| ≤ b k)
    (hw : ∀ i, 0 < w i) :
    ∃ i, w i < applyRow (boxPair A c b) w i := by
  obtain ⟨k⟩ := (inferInstance : Nonempty ι)
  obtain ⟨i, hi, hmax⟩ := max_ratio (q := v) ⟨k, hv k⟩ hw
  have h0 : 0 < invD d B i := div_pos one_pos (hD i)
  have h1 : invD d B i ≤ c i + b i := by linarith only [(abs_le.mp (hbox i)).2]
  have h2 (j : ι) : lowerPair d A B i j ≤ boxPair A c b i j :=
    mul_le_mul h1 (pair_bound A hbox i j) (abs_nonneg _) (h0.le.trans h1)
  refine ⟨i, (mul_lt_mul_iff_of_pos_right (div_pos hi (hw i))).mp ?_⟩
  rw [mul_div_cancel₀ _ (hw i).ne', applyRow, sum_mul]
  refine (hl i).trans_le (sum_le_sum ?_)
  intro j _
  calc
    lowerPair d A B i j * v j ≤ lowerPair d A B i j * (w j / w i * v i) :=
      mul_le_mul_of_nonneg_left (hmax j) (mul_nonneg h0.le (abs_nonneg _))
    _ ≤ boxPair A c b i j * (w j / w i * v i) :=
      mul_le_mul_of_nonneg_right (h2 j) (mul_pos (div_pos (hw j) (hw i)) hi).le
    _ = _ := by ring

#print axioms signed_obstruction
#print axioms clipped_obstruction
#print axioms two_step_obstruction

end
end Gap.Separation

