import AreaDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- The finite-section weighted row lemma. All comparisons use finite sums.
   A transfer cutoff J can be chosen separately for each section. -/
namespace Area
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

lemma p_pos (i : ℕ) : 0 < p i := by unfold p; positivity

lemma d_pos {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (i : ℕ) : 0 < d w i :=
  div_pos (hw i) (p_pos i)

private lemma d_mul_p (w : ℕ → ℝ) (i : ℕ) : d w i * p i = w i :=
  div_mul_cancel₀ _ (p_pos i).ne'

private lemma back_step (i k : ℕ) : back (i+1) (k+1) = back i k := by
  unfold back
  split_ifs <;> omega

private lemma loss_prefix (x : ℝ) (i J : ℕ) :
    (∑ k ∈ range J, if k+1 ≤ i then 2*x else 0) = 2 * (min J i : ℕ) * x := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih]
    by_cases h : J+1 ≤ i
    · rw [if_pos h, min_eq_left h, min_eq_left (by omega : J ≤ i)]
      push_cast
      ring
    · rw [if_neg h, min_eq_right (by omega : i ≤ J+1), min_eq_right (by omega : i ≤ J)]
      ring

/- The two shifted windows overlap except for their endpoints. This identity
   retains all weight modifications, even when the window reaches the head. -/
private lemma window (w : ℕ → ℝ) (i J : ℕ) :
    (∑ k ∈ range J, (d w (i+1+(k+1)) + d w (back (i+1) (k+1)))) -
      (∑ k ∈ range J, (d w (i+(k+1)) + d w (back i (k+1)))) =
    d w (i+J+1) - d w (i+1) + d w i - d w (back i J) := by
  induction J with
  | zero => simp [back]
  | succ J ih =>
    rw [sum_range_succ, sum_range_succ, back_step,
        show i+1+(J+1) = i+J.succ+1 by omega,
        show i+(J+1) = i+J+1 by omega]
    linarith

private lemma prefix_diff {w : ℕ → ℝ} {i : ℕ} (hi : w (i+1) = w i) (J : ℕ) :
    (∑ k ∈ range J, coef w (i+1) (k+1)) - (∑ k ∈ range J, coef w i (k+1)) =
    (d w (i+J+1) - d w (back i J) +
       p (min J i) * d w i - p (min J (i+1)) * d w (i+1)) / w i := by
  unfold coef
  simp only [hi, ← sum_div, ← sub_div, sum_sub_distrib, loss_prefix]
  congr 1
  unfold p
  linarith only [window w i J]

private lemma reciprocal_window {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 < a) (hab : a ≤ b) :
    t / b - t / a ≤ 0 := sub_nonpos.mpr (div_le_div_of_nonneg_left ht ha hab)

/- For J ≤ i the right and left endpoints have product
   (p_i + 2 + 2J)(p_i - 2J) ≤ p_i(p_i + 2). -/
private lemma inner_window {t x y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) (hx : 0 < x-y) :
    t / (x+y+2) - t / (x-y) + (y+1) * (t / x) - (y+1) * (t / (x+2)) ≤ 0 := by
  have hx' : 0 < x := by linarith
  have h : t / (x+y+2) - t / (x-y) + (y+1) * (t / x) - (y+1) * (t / (x+2)) =
      -(2*t*y*(y+1)*(y+2)) / ((x+y+2)*(x-y)*x*(x+2)) := by
    field_simp
    ring
  rw [h]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)

theorem tailPrefix {w : ℕ → ℝ} {N i : ℕ} (hw : ∀ m, 0 < w m)
    (hmin : ∀ m, w N ≤ w m) (hflat : ∀ m, N ≤ m → w m = w N) (hi : N ≤ i) (J : ℕ) :
    (∑ k ∈ range J, coef w (i+1) (k+1)) ≤ ∑ k ∈ range J, coef w i (k+1) := by
  have h : w (i+1) = w i := (hflat _ (by omega)).trans (hflat _ hi).symm
  rw [← sub_nonpos, prefix_diff h]
  apply div_nonpos_of_nonpos_of_nonneg _ (hw i).le
  have hback : w N / p (back i J) ≤ d w (back i J) :=
    div_le_div_of_nonneg_right (hmin _) (p_pos _).le
  have hfront : d w (i+J+1) = w N / p (i+J+1) := by
    unfold d
    rw [hflat _ (by omega : N ≤ i+J+1)]
  rw [hfront]
  by_cases hj : J ≤ i
  · rw [min_eq_left hj, min_eq_left (by omega : J ≤ i+1)]
    have hp : p (back i J) = p i - 2*(J:ℝ) := by
      rw [back, if_pos hj]
      unfold p
      rw [Nat.cast_sub hj]
      ring
    have hq : p (i+J+1) = p i + 2*(J:ℝ) + 2 := by unfold p; push_cast; ring
    have hr : p (i+1) = p i + 2 := by unfold p; push_cast; ring
    have hi' := p_pos (back i J)
    rw [hp] at hi'
    have hwin := inner_window (hw N).le (by positivity : 0 ≤ 2*(J:ℝ)) hi'
    rw [← hp, ← hq, ← hr, ← show p J = 2*(J:ℝ)+1 from rfl] at hwin
    have di : d w i = w N / p i := by rw [d, hflat _ hi]
    have dj : d w (i+1) = w N / p (i+1) := by rw [d, h, hflat _ hi]
    rw [di, dj]
    linarith only [hwin, hback]
  · rw [min_eq_right (by omega : i ≤ J), min_eq_right (by omega : i+1 ≤ J),
        mul_comm (p i), mul_comm (p (i+1)), d_mul_p, d_mul_p, h]
    have hj' : back i J ≤ i+J+1 := by rw [back, if_neg hj]; omega
    have hle : p (back i J) ≤ p (i+J+1) := by
      unfold p
      linarith [(Nat.cast_le.mpr hj' : (back i J : ℝ) ≤ ((i+J+1 : ℕ) : ℝ))]
    linarith only [hback, reciprocal_window (hw N).le (p_pos _) hle]


/- Summation by parts without an infinite-series hypothesis. The remainder
   after anchoring at the next transfer is nonnegative by induction. -/
private lemma prefix_weighted {f a : ℕ → ℝ} (hf : ∀ j, 0 < j → 0 ≤ f j)
    (hmono : ∀ j, 0 < j → f (j+1) ≤ f j)
    (ha : ∀ J, 0 ≤ ∑ k ∈ range J, a k) (J : ℕ) :
    0 ≤ ∑ k ∈ range J, f (k+1) * a k := by
  have aux : f (J+1) * (∑ k ∈ range J, a k) ≤ ∑ k ∈ range J, f (k+1) * a k := by
    induction J with
    | zero => simp
    | succ J ih =>
      apply le_trans (mul_le_mul_of_nonneg_right (hmono (J+1) (by omega)) (ha _))
      rw [sum_range_succ, sum_range_succ, mul_add]
      exact add_le_add ih le_rfl
  exact (mul_nonneg (hf _ (by omega)) (ha J)).trans aux

theorem tailRow {f w : ℕ → ℝ} {N i : ℕ} (hf : ∀ j, 0 < j → 0 ≤ f j)
    (hmono : ∀ j, 0 < j → f (j+1) ≤ f j) (hw : ∀ m, 0 < w m)
    (hmin : ∀ m, w N ≤ w m) (hflat : ∀ m, N ≤ m → w m = w N) (hi : N ≤ i) (J : ℕ) :
    row f w i J ≤ row f w N J := by
  induction i, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    apply le_trans _ ih
    have h := prefix_weighted (a := fun k => coef w i (k+1) - coef w (i+1) (k+1))
      hf hmono (fun K => by
        rw [sum_sub_distrib]
        exact sub_nonneg.mpr (tailPrefix hw hmin hflat hi K)) J
    simp only [mul_sub, sum_sub_distrib, sub_nonneg] at h
    exact h

lemma entry_nonneg {f : ℕ → ℝ} (hf : ∀ j, 0 < j → 0 ≤ f j) (i m : ℕ) :
    0 ≤ entry f i m := by
  unfold entry
  apply add_nonneg _ (hf _ (by omega))
  split_ifs <;> first | exact le_rfl | exact hf _ (by omega)

lemma entry_symm (f : ℕ → ℝ) (i m : ℕ) : entry f i m = entry f m i := by
  unfold entry
  rw [Nat.add_comm i m]
  split_ifs <;> first | rfl | omega

private lemma reverse_head (f w : ℕ → ℝ) (i : ℕ) :
    (∑ k ∈ range i, f (k+1) * d w (back i (k+1))) =
    ∑ m ∈ range i, f (i-m) * d w m := by
  refine sum_bij (fun k _ => i-(k+1)) ?_ ?_ ?_ ?_
  · intro k hk
    change i-(k+1) ∈ range i
    exact mem_range.mpr (by have := mem_range.mp hk; omega)
  · intro a ha b hb he
    change i-(a+1) = i-(b+1) at he
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    omega
  · intro m hm
    have := mem_range.mp hm
    refine ⟨i-(m+1), mem_range.mpr (by omega), ?_⟩
    change i-(i-(m+1)+1) = m
    omega
  · intro k hk
    have := mem_range.mp hk
    rw [back, if_pos (by omega : k+1 ≤ i), show i-(i-(k+1)) = k+1 by omega]

/- At cutoff i+K the reflected part includes precisely columns 0,...,K-1.
   The loss is kept as a signed term and never estimated in isolation. -/
theorem row_expand {f w : ℕ → ℝ} (hw : ∀ i, 0 < w i) (i K : ℕ) :
    row f w i (i+K) * w i =
      (∑ k ∈ range (i+K), f (k+1) * d w (i+(k+1))) +
      ((∑ m ∈ range i, f (i-m) * d w m) +
       ∑ m ∈ range K, f (i+m+1) * d w m) - loss f i * d w i := by
  unfold row coef
  simp only [sum_mul, mul_assoc, div_mul_cancel₀ _ (hw i).ne', mul_sub, mul_add,
      sum_sub_distrib, sum_add_distrib]
  have hb : (∑ k ∈ range (i+K), f (k+1) * d w (back i (k+1))) =
      (∑ m ∈ range i, f (i-m) * d w m) + ∑ m ∈ range K, f (i+m+1) * d w m := by
    rw [sum_range_add, reverse_head]
    congr 1
    refine sum_congr rfl ?_
    intro m _
    rw [back, if_neg (by omega : ¬ i+m+1 ≤ i), show i+m+1-i-1 = m by omega]
  rw [hb]
  congr 1
  rw [sum_range_add, loss]
  have hz : (∑ k ∈ range K, f (i+k+1) * (if i+k+1 ≤ i then 2 * d w i else 0)) = 0 := by
    refine sum_eq_zero ?_
    intro k _
    rw [if_neg (by omega : ¬ i+k+1 ≤ i), mul_zero]
  rw [hz, add_zero, mul_sum, sum_mul]
  refine sum_congr rfl ?_
  intro k hk
  have hk' : k+1 ≤ i := mem_range.mp hk
  rw [if_pos hk']
  ring

private lemma column_split (f w : ℕ → ℝ) (i M : ℕ) :
    (∑ m ∈ range (i+1+M), entry f i m * d w m) =
      (∑ k ∈ range M, f (k+1) * d w (i+(k+1))) +
      ((∑ m ∈ range i, f (i-m) * d w m) +
       ∑ m ∈ range (i+1+M), f (i+m+1) * d w m) := by
  unfold entry
  simp only [add_mul, sum_add_distrib]
  rw [sum_range_add _ (i+1) M, sum_range_succ _ i, if_neg (lt_irrefl i), if_neg (lt_irrefl i),
      zero_mul, add_zero, ← add_assoc, add_comm (∑ k ∈ range M, f (k+1) * d w (i+(k+1))) _]
  congr 1
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl ?_
    intro m hm
    rw [if_neg (not_lt_of_ge (mem_range.mp hm).le), if_pos (mem_range.mp hm)]
  · refine sum_congr rfl ?_
    intro k _
    rw [if_pos (by omega : i < i+1+k), show i+1+k-i = k+1 by omega,
      show i+1+k = i+(k+1) by omega]

theorem column_le {f w : ℕ → ℝ} (hf : ∀ j, 0 < j → 0 ≤ f j) (hw : ∀ i, 0 < w i)
    {i n K : ℕ} (hi : i < n) (hk : n ≤ K) {b : ℝ} (hr : row f w i (i+K) ≤ b) :
    (∑ m ∈ range n, entry f i m * d w m) ≤ (b * p i + loss f i) * d w i := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ n from hi)
  have a : (∑ k ∈ range M, f (k+1) * d w (i+(k+1))) ≤
      ∑ k ∈ range (i+K), f (k+1) * d w (i+(k+1)) := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
    exact fun k _ _ => mul_nonneg (hf _ (by omega)) (d_pos hw _).le
  have c : (∑ m ∈ range (i+1+M), f (i+m+1) * d w m) ≤
      ∑ m ∈ range K, f (i+m+1) * d w m := by
    apply sum_le_sum_of_subset_of_nonneg (range_mono hk)
    exact fun m _ _ => mul_nonneg (hf _ (by omega)) (d_pos hw _).le
  have r := mul_le_mul_of_nonneg_right hr (hw i).le
  rw [row_expand hw] at r
  rw [column_split, add_mul, mul_assoc, mul_comm (p i), d_mul_p]
  linarith only [r, a, c]

/- The diagonal counterterm is subtracted exactly after Schur's inequality.
   The coordinates y and the test vector d need no common sign. -/
theorem schur {f w : ℕ → ℝ} (hf : ∀ j, 0 < j → 0 ≤ f j) (hw : ∀ i, 0 < w i)
    {n : ℕ} {b : ℝ} (hc : ∀ i, i < n →
      (∑ m ∈ range n, entry f i m * d w m) ≤ (b * p i + loss f i) * d w i)
    (y : ℕ → ℝ) : form f n y ≤ b * energy n y := by
  let s := fun i => y i / d w i
  have hy : ∀ i, y i = d w i * s i :=
    fun i => (mul_div_cancel₀ _ (d_pos hw i).ne').symm
  let r := fun i m => entry f i m * d w m * (d w i * s i ^ 2)
  have hpair : (∑ i ∈ range n, ∑ m ∈ range n, entry f i m * y i * y m) * 2 ≤
      ∑ i ∈ range n, ∑ m ∈ range n, (r i m + r m i) := by
    simp only [sum_mul]
    refine sum_le_sum (fun i _ => sum_le_sum (fun m _ => ?_))
    dsimp only [r]
    rw [entry_symm f m i, hy i, hy m]
    have hp := mul_nonneg (mul_nonneg (mul_nonneg (entry_nonneg hf i m)
      (d_pos hw i).le) (d_pos hw m).le) (sq_nonneg (s i - s m))
    linarith only [hp]
  simp only [sum_add_distrib] at hpair
  rw [sum_comm (f := fun i m => r m i)] at hpair
  have hrows : (∑ i ∈ range n, ∑ m ∈ range n, r i m) ≤
      b * energy n y + ∑ i ∈ range n, loss f i * y i ^ 2 := by
    rw [energy, mul_sum, ← sum_add_distrib]
    refine sum_le_sum (fun i hi => ?_)
    dsimp only [r]
    rw [← sum_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (hc i (mem_range.mp hi))
      (mul_nonneg (d_pos hw i).le (sq_nonneg _)))
    rw [hy i]
    exact le_of_eq (by ring)
  unfold form
  linarith only [hrows, hpair]

/- Every leading section, including the empty one. No dependence on a
   limiting eigenvector or any uniform bound on support size is required. -/
theorem finiteBound {f w : ℕ → ℝ} {N : ℕ} {b : ℝ}
    (hf : ∀ j, 0 < j → 0 ≤ f j) (hmono : ∀ j, 0 < j → f (j+1) ≤ f j)
    (hw : ∀ i, 0 < w i) (hmin : ∀ i, w N ≤ w i)
    (hflat : ∀ i, N ≤ i → w i = w N)
    (hrow : ∀ i, i ≤ N → ∀ J, 3*N ≤ J → row f w i J ≤ b)
    (n : ℕ) (y : ℕ → ℝ) : form f n y ≤ b * energy n y := by
  apply schur hf hw _ y
  intro i hi
  apply column_le hf hw hi (show n ≤ n+3*N by omega)
  rcases le_total i N with h | h
  · exact hrow i h _ (by omega)
  · exact (tailRow hf hmono hw hmin hflat h _).trans (hrow N le_rfl _ (by omega))

end
end Area
