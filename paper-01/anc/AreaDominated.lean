import AreaRow

/- Section 4. Positive diagonal losses do not follow from entrywise
   domination. Use discrete convexity of d to compare entire signed rows. -/
namespace Area
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

private lemma reciprocal_convex {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x-2) :
    2*(t/x) ≤ t/(x-2) + t/(x+2) := by
  have hx' : 0 < x := by linarith
  have h : t/(x-2) + t/(x+2) - 2*(t/x) = 8*t/((x-2)*x*(x+2)) := by
    field_simp
    ring
  rw [← sub_nonneg, h]
  positivity

/- The finite test includes i=N, since its left neighbor can be a modified
   weight. Only for i>N are all three factors of the reciprocal form. -/
theorem extend_convex {w : ℕ → ℝ} {N : ℕ} (hw : ∀ i, 0 < w i)
    (hflat : ∀ i, N ≤ i → w i = w N)
    (hconvex : ∀ i, 0 < i → i ≤ N → 2 * d w i ≤ d w (i-1) + d w (i+1))
    (i : ℕ) (hi : 0 < i) : 2 * d w i ≤ d w (i-1) + d w (i+1) := by
  by_cases h : i ≤ N
  · exact hconvex i hi h
  have hm : p (i-1) = p i - 2 := by
    unfold p
    rw [Nat.cast_sub (show 1 ≤ i from hi)]
    push_cast
    ring
  have hp : p (i+1) = p i + 2 := by unfold p; push_cast; ring
  have hx := p_pos (i-1)
  rw [hm] at hx
  unfold d
  rw [hflat _ (by omega : N ≤ i), hflat _ (by omega : N ≤ i-1),
      hflat _ (by omega : N ≤ i+1), hm, hp]
  exact reciprocal_convex (hw N).le hx

private lemma slopes {a : ℕ → ℝ}
    (ha : ∀ i, 0 < i → 2 * a i ≤ a (i-1) + a (i+1))
    {m n : ℕ} (h : m ≤ n) : a (m+1) - a m ≤ a (n+1) - a n := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have hn := ha (n+1) (by omega)
    rw [Nat.add_sub_cancel] at hn
    linarith only [hn, ih]

lemma midpoint {a : ℕ → ℝ}
    (ha : ∀ i, 0 < i → 2 * a i ≤ a (i-1) + a (i+1))
    {i j : ℕ} (h : j ≤ i) : 2 * a i ≤ a (i+j) + a (i-j) := by
  induction j with
  | zero => simp [two_mul]
  | succ j ih =>
    have hs := slopes ha (show i-(j+1) ≤ i+j by omega)
    rw [show i-(j+1)+1 = i-j by omega, show i+j+1 = i+j.succ by omega] at hs
    linarith only [hs, ih (by omega)]

theorem coef_nonneg {w : ℕ → ℝ} {N : ℕ} (hw : ∀ i, 0 < w i)
    (hflat : ∀ i, N ≤ i → w i = w N)
    (hconvex : ∀ i, 0 < i → i ≤ N → 2 * d w i ≤ d w (i-1) + d w (i+1))
    (i j : ℕ) : 0 ≤ coef w i j := by
  unfold coef
  apply div_nonneg _ (hw i).le
  by_cases h : j ≤ i
  · rw [if_pos h, back, if_pos h]
    exact sub_nonneg.mpr (midpoint (extend_convex hw hflat hconvex) h)
  · rw [if_neg h, sub_zero]
    exact add_nonneg (d_pos hw _).le (d_pos hw _).le

theorem row_dominated {f u w : ℕ → ℝ} {N : ℕ}
    (hfu : ∀ j, 0 < j → f j ≤ u j) (hw : ∀ i, 0 < w i)
    (hflat : ∀ i, N ≤ i → w i = w N)
    (hconvex : ∀ i, 0 < i → i ≤ N → 2 * d w i ≤ d w (i-1) + d w (i+1))
    (i J : ℕ) : row f w i J ≤ row u w i J :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hfu (k+1) (by omega))
    (coef_nonneg hw hflat hconvex _ _)

/- The dominated sequence need not be monotone or strictly below u. -/
theorem finiteDominated {f u w : ℕ → ℝ} {N : ℕ} {b : ℝ}
    (hf : ∀ j, 0 < j → 0 ≤ f j) (hfu : ∀ j, 0 < j → f j ≤ u j)
    (hmono : ∀ j, 0 < j → u (j+1) ≤ u j)
    (hw : ∀ i, 0 < w i) (hmin : ∀ i, w N ≤ w i)
    (hflat : ∀ i, N ≤ i → w i = w N)
    (hconvex : ∀ i, 0 < i → i ≤ N → 2 * d w i ≤ d w (i-1) + d w (i+1))
    (hrow : ∀ i, i ≤ N → ∀ J, 3*N ≤ J → row u w i J ≤ b)
    (n : ℕ) (y : ℕ → ℝ) : form f n y ≤ b * energy n y := by
  have hu : ∀ j, 0 < j → 0 ≤ u j := fun j h => (hf j h).trans (hfu j h)
  refine schur hf hw (fun i hi => ?_) y
  apply column_le hf hw hi (show n ≤ n+3*N by omega)
  apply le_trans (row_dominated hfu hw hflat hconvex _ _)
  rcases le_total i N with h | h
  · exact hrow i h _ (by omega)
  · exact (tailRow hu hmono hw hmin hflat h _).trans (hrow N le_rfl _ (by omega))

end
end Area
