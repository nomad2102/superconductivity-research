import AreaDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace Area
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

private def pr (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, f (i+1)
private lemma pr_succ (f : ℕ → ℝ) (n : ℕ) : pr f (n+1) = pr f n + f (n+1) :=
  sum_range_succ _ _

private lemma rowsum (f : ℕ → ℝ) (i n : ℕ) :
    ∑ m ∈ range n, entry f i m =
      pr f (n-(i+1)) + pr f (i+n) - pr f (i-n) := by
  induction n with
  | zero => simp [pr]
  | succ m ih =>
    rw [sum_range_succ,ih,show i+m.succ = i+m+1 by omega,pr_succ f (i+m)]
    unfold entry
    rcases lt_trichotomy i m with h|h|h
    · rw [if_pos h, show m.succ - (i+1) = (m-(i+1))+1 by omega,
        pr_succ f (m-(i+1)), show m-(i+1)+1=m-i by omega, show i-m.succ=i-m by omega]
      ring
    · subst m
      simp
    · rw [if_neg (by omega : ¬i<m),if_pos h,show i-m=i-m.succ+1 by omega,
        pr_succ f (i-m.succ),show m.succ-(i+1)=m-(i+1) by omega]
      ring

private lemma pbound {f : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ j, 0 < j → f j ≤ D / (j:ℝ)^2) (n : ℕ) : pr f n ≤ 2*D := by
  cases n with
  | zero => simp [pr,hD]
  | succ k =>
    have main : pr f (k+1) + D / ((k:ℝ)+1) ≤ 2*D := by
      induction k with
      | zero =>
        have h := hf 1 (by decide)
        norm_num [pr] at h ⊢
        linarith
      | succ k ih =>
        rw [pr_succ]
        have h := hf (k+1+1) (by omega)
        push_cast at h ⊢
        have hs : D / ((k:ℝ)+1+1)^2 + D/((k:ℝ)+1+1) ≤ D/((k:ℝ)+1) := by
          rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff (by positivity) (by positivity)]
          nlinarith [mul_nonneg hD (Nat.cast_nonneg (α:=ℝ) k)]
        linarith
    exact le_trans (le_add_of_nonneg_right (by positivity)) main

lemma en_nonneg (n : ℕ) (y : ℕ → ℝ) : 0 ≤ energy n y := by
  unfold energy p
  exact sum_nonneg (fun i _ => by positivity)

theorem form_error {f : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ j, 0 < j → |f j| ≤ D / (j:ℝ)^2) (n : ℕ) (y : ℕ → ℝ) :
    form f n y ≤ (8*D) * energy n y := by
  let g := fun j => |f j|
  have he : ∀ i m, |entry f i m| ≤ entry g i m := by
    intro i m
    simp only [entry, g]
    split_ifs <;> first | exact abs_add_le _ _ | simp
  have hs : ∀ i m, entry g i m = entry g m i := by
    intro i m
    unfold entry
    rw [Nat.add_comm i m]
    split_ifs <;> first | rfl | omega
  have hr : ∀ i, (∑ m ∈ range n, entry g i m) ≤ 4*D := by
    intro i
    rw [rowsum]
    have h : 0 ≤ pr g (i-n) := sum_nonneg (fun _ _ => abs_nonneg _)
    linarith [pbound hD hf (n-(i+1)),pbound hD hf (i+n)]
  have hl : ∀ i, -(loss f i) ≤ 4*D := by
    intro i
    have h : -pr f i ≤ pr g i := by
      unfold pr
      rw [← sum_neg_distrib]
      exact sum_le_sum fun _ _ => neg_le_abs _
    change -(2 * pr f i) ≤ _
    linarith [pbound hD hf i]
  let r := fun i j => entry g i j * y i ^ 2
  have hd : (∑ i ∈ range n, ∑ j ∈ range n, entry f i j * y i * y j) * 2 ≤
      ∑ i ∈ range n, ∑ j ∈ range n, (r i j + r j i) := by
    simp only [sum_mul]
    refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
    dsimp [r]
    rw [hs j i]
    obtain ⟨l,u⟩ := abs_le.mp (he i j)
    nlinarith only [mul_nonneg (sub_nonneg.mpr u) (sq_nonneg (y i + y j)),
      mul_nonneg (sub_nonneg.mpr l) (sq_nonneg (y i - y j))]
  simp only [sum_add_distrib] at hd
  rw [sum_comm (f := fun i j => r j i)] at hd
  have hsum : (∑ i ∈ range n, ∑ j ∈ range n, r i j) -
      (∑ i ∈ range n, loss f i * y i^2) ≤ 8*D*energy n y := by
    unfold energy
    rw [← sum_sub_distrib,mul_sum]
    refine sum_le_sum (fun i _ => ?_)
    dsimp [r]
    rw [← sum_mul,← sub_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hi : 1 ≤ p i := by unfold p; linarith [Nat.cast_nonneg (α:=ℝ) i]
    linarith [hr i,hl i,mul_le_mul_of_nonneg_left hi hD]
  unfold form
  linarith

theorem form_lcomb (f g : ℕ → ℝ) (a b : ℝ) (n : ℕ) (y : ℕ → ℝ) :
    form (fun j => a*f j + b*g j) n y = a * form f n y + b * form g n y := by
  have he (i m : ℕ) : entry (fun j => a*f j + b*g j) i m =
      a*entry f i m + b*entry g i m := by unfold entry; split_ifs <;> ring
  have hl (i : ℕ) : loss (fun j => a*f j + b*g j) i =
      a*loss f i + b*loss g i := by
    unfold loss
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    ring
  simp only [form,he,hl,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  ring

#print axioms form_error
#print axioms form_lcomb
end
end Area
