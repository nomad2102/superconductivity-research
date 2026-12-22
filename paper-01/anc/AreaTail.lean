import AreaDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- Remainder for the transfer cutoff 3N. All estimates are on finite
   prefixes, so no invocation of convergence or of an integral test is needed. -/
namespace Area
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

private lemma reciprocal_pair {x a b : ℝ} (hx : 0 < x)
    (ha : 2*x+3 ≤ a) (hb : 2*x+1 ≤ b) :
    1/a + 1/b ≤ 4/(3*(x+1)) := by
  apply le_trans (add_le_add
    (div_le_div_of_nonneg_left zero_le_one (by positivity) ha)
    (div_le_div_of_nonneg_left zero_le_one (by positivity) hb))
  have e : 4/(3*(x+1)) - (1/(2*x+3) + 1/(2*x+1)) =
      4*x*(x+2) / (3*(x+1)*(2*x+3)*(2*x+1)) := by
    field_simp
    ring
  rw [← sub_nonneg, e]
  positivity

private lemma cube_tail {x L : ℝ} (hx : 0 < x) (hL : 0 ≤ L) :
    L/(x+1)^2 * (4/(3*(x+1))) ≤ 2*L/(3*x^2) - 2*L/(3*(x+1)^2) := by
  have e : 2*L/(3*x^2) - 2*L/(3*(x+1)^2) - L/(x+1)^2 * (4/(3*(x+1))) =
      2*L*(3*x+1) / (3*x^2*(x+1)^3) := by
    field_simp
    ring
  rw [← sub_nonneg, e]
  positivity

/- Transfer j=k+1 sees two tail columns, i+j and j-i-1. Put x=k-N,
   so the denominators in the row are at least 2x+3 and 2x+1. -/
private lemma tail_term {f w : ℕ → ℝ} {N i k : ℕ} {L : ℝ}
    (hf : ∀ j, 0 < j → 0 ≤ f j) (hcap : ∀ j, 0 < j → f j ≤ L/(j:ℝ)^2)
    (hw : ∀ i, 0 < w i) (hflat : ∀ i, N ≤ i → w i = w N)
    (hN : 0 < N) (hi : i ≤ N) (hk : 3*N ≤ k) (hL : 0 ≤ L) :
    f (k+1) * coef w i (k+1) ≤
      w N / w i * (2*L / (3*((k:ℝ)-N)^2)) -
      w N / w i * (2*L / (3*(((k+1:ℕ):ℝ)-N)^2)) := by
  let x := (k:ℝ) - (N:ℝ)
  have hx : 0 < x := sub_pos.mpr (Nat.cast_lt.mpr (by omega : N < k))
  have ha : 2*x + 3 ≤ p (i+(k+1)) := by
    unfold p
    dsimp only [x]
    push_cast
    linarith [(Nat.cast_nonneg (α := ℝ) i), (Nat.cast_nonneg (α := ℝ) N)]
  have hb : 2*x + 1 ≤ p (k-i) := by
    unfold p
    dsimp only [x]
    rw [Nat.cast_sub (by omega : i ≤ k)]
    linarith [(Nat.cast_le.mpr hi : (i:ℝ) ≤ (N:ℝ))]
  have hsum := reciprocal_pair hx ha hb
  have hsq : (x+1)^2 ≤ ((k+1:ℕ):ℝ)^2 := by
    have hle : x+1 ≤ ((k+1:ℕ):ℝ) := by
      dsimp only [x]
      push_cast
      linarith [(Nat.cast_nonneg (α := ℝ) N)]
    rw [sq, sq]
    exact mul_self_le_mul_self (by positivity) hle
  have hf' := (hcap (k+1) (by omega)).trans (div_le_div_of_nonneg_left hL (by positivity) hsq)
  have hterm := (mul_le_mul_of_nonneg_left hsum (hf (k+1) (by omega))).trans
    (mul_le_mul_of_nonneg_right hf' (by positivity))
  have he : f (k+1) * coef w i (k+1) = w N / w i *
      (f (k+1) * (1/p (i+(k+1)) + 1/p (k-i))) := by
    unfold coef back d
    rw [if_neg (by omega : ¬ k+1 ≤ i), if_neg (by omega : ¬ k+1 ≤ i),
        show k+1-i-1 = k-i by omega, hflat _ (by omega : N ≤ i+(k+1)),
        hflat _ (by omega : N ≤ k-i)]
    ring
  have he' : ((k+1:ℕ):ℝ) - N = x+1 := by dsimp only [x]; push_cast; ring
  rw [he, he', ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hterm.trans (cube_tail hx hL))
    (div_pos (hw N) (hw i)).le

theorem rowTail {f w : ℕ → ℝ} {N i J : ℕ} {L : ℝ}
    (hf : ∀ j, 0 < j → 0 ≤ f j) (hcap : ∀ j, 0 < j → f j ≤ L / (j:ℝ)^2)
    (hw : ∀ i, 0 < w i) (hflat : ∀ i, N ≤ i → w i = w N)
    (hN : 0 < N) (hi : i ≤ N) (hJ : 3*N ≤ J) (hL : 0 ≤ L) :
    row f w i J ≤ row f w i (3*N) + (w N / w i) * (2*L / (3 * (2*(N:ℝ))^2)) := by
  let R := fun k : ℕ => (w N / w i) * (2*L / (3*((k:ℝ)-N)^2))
  have h : row f w i J + R J ≤ row f w i (3*N) + R (3*N) := by
    induction J, hJ using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hs : row f w i (k+1) = row f w i k + f (k+1) * coef w i (k+1) :=
        sum_range_succ _ k
      have ht : f (k+1) * coef w i (k+1) ≤ R k - R (k+1) :=
        tail_term hf hcap hw hflat hN hi hk hL
      linarith only [hs, ht, ih]
  have hR : 0 ≤ R J := mul_nonneg (div_pos (hw N) (hw i)).le (by positivity)
  have h0 : R (3*N) = (w N / w i) * (2*L / (3 * (2*(N:ℝ))^2)) := by
    dsimp only [R]
    rw [show ((3*N:ℕ):ℝ) - N = 2*(N:ℝ) by push_cast; ring]
  rw [h0] at h
  linarith only [h, hR]

end
end Area
