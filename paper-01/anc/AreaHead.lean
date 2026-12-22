import AreaInteger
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

def transfer (A B C : ℕ) (j : ℕ) : ℝ := (A:ℝ) / denom B C j

def wr (v : Witness) (i : ℕ) : ℝ := v.w i

lemma scale_pos : (0 : ℝ) < scale := by norm_num [scale]
lemma pp_pos (j : ℕ) : 0 < pp j := by unfold pp; omega
lemma denom_pos {C : ℕ} (hC : 0 < C) (B j : ℕ) (hj : 0 < j) : 0 < denom B C j := by
  unfold denom
  positivity

lemma scaled {b : ℕ} (a : ℕ) (hb : 0 < b) :
    (down a b:ℝ) ≤ (scale:ℝ)*((a:ℝ)/b) ∧ (scale:ℝ)*((a:ℝ)/b) ≤ up a b := by
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  rw [← mul_div_assoc,le_div_iff₀ hbr,div_le_iff₀ hbr]
  have l : down a b * b ≤ scale*a := Nat.div_mul_le_self _ _
  have t : scale*a < up a b * b := by
    unfold up down
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (scale*a/b)]
    have ha := Nat.mod_add_div (scale*a) b
    have hh := Nat.mod_lt (scale*a) hb
    omega
  exact ⟨by exact_mod_cast l,by exact_mod_cast t.le⟩

lemma wr_scaled (v : Witness) (i : ℕ) :
    (down (v.w i) (pp i):ℝ) ≤ (scale:ℝ)*d (wr v) i ∧
    (scale:ℝ)*d (wr v) i ≤ up (v.w i) (pp i) := by
  have h := scaled (v.w i) (pp_pos i)
  simpa only [pp,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,d,wr,p] using h

lemma sumN_cast (f : ℕ → ℕ) (n : ℕ) :
    (sumN f n : ℝ) = ∑ i ∈ range n, (f (i+1):ℝ) := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,Nat.cast_add,ih,sum_range_succ]

lemma through_get {P : ℕ → Bool} {n : ℕ} (h : through P n = true)
    {i : ℕ} (hi : i ≤ n) : P i = true := by
  induction n with
  | zero => simpa [show i = 0 by omega] using (show P 0 = true from h)
  | succ n ih =>
    rw [through, Bool.and_eq_true] at h
    by_cases he : i = n+1
    · exact he.symm ▸ h.2
    exact ih h.1 (by omega)

lemma wr_flat (v : Witness) (i : ℕ) (hi : v.N ≤ i) : wr v i = wr v v.N := by
  simp only [wr,Witness.w,min_eq_right hi,min_self]

lemma wr_pos_min {v : Witness} {A B C K : ℕ} (hw : 0 < v.w v.N)
    (hs : through (headOK v.N A B C K v.w) v.N = true) :
    (∀ i, 0 < wr v i) ∧ (∀ i, wr v v.N ≤ wr v i) := by
  have h : ∀ i, wr v v.N ≤ wr v i := by
    intro i
    by_cases hi : i ≤ v.N
    · have hh := through_get hs hi
      simp only [headOK,Bool.and_eq_true,decide_eq_true_eq] at hh
      unfold wr
      exact_mod_cast hh.1.1
    · exact le_of_eq (wr_flat v i (by omega)).symm
  exact ⟨fun i => lt_of_lt_of_le (show 0 < wr v v.N by unfold wr; exact_mod_cast hw) (h i),h⟩

lemma wr_convex {v : Witness} {A B C K : ℕ}
    (hs : through (headOK v.N A B C K v.w) v.N = true)
    (i : ℕ) (h0 : 0 < i) (hi : i ≤ v.N) :
    2 * d (wr v) i ≤ d (wr v) (i-1) + d (wr v) (i+1) := by
  have hh := through_get hs hi
  simp only [headOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hh
  have hc := hh.1.2.resolve_left (by omega)
  simp only [convexOK,decide_eq_true_eq] at hc
  have hp (j : ℕ) : 0 < p j := by unfold p; positivity
  have ht (j : ℕ) : (pp j : ℝ) = p j := by simp [p,pp]
  unfold d
  rw [← mul_div_assoc,div_add_div _ _ (hp _).ne' (hp _).ne',
    div_le_div_iff (hp i) (mul_pos (hp _) (hp _)), ← mul_assoc]
  have h' : (2:ℝ)*v.w i*pp (i-1)*pp (i+1) ≤
      ((v.w (i-1):ℝ)*pp (i+1)+v.w (i+1)*pp (i-1))*pp i := by exact_mod_cast hc
  rw [mul_comm (p (i-1)) (wr v (i+1))]
  simpa only [ht,wr] using h'

lemma oneTerm {A B C i j : ℕ} (v : Witness) (hC : 0 < C)
    (hj : 0 < j) (hi : 0 < wr v i) :
    (scale:ℝ)^2 * wr v i * (transfer A B C j * coef (wr v) i j) ≤
      (gain A B C v.w i j:ℝ) - cost A B C v.w i j := by
  have h1 := scaled A (denom_pos hC B j hj)
  have h2 := wr_scaled v (i+j)
  have h3 := wr_scaled v (back i j)
  have h4 := wr_scaled v i
  have ht : 0 ≤ (scale:ℝ) * transfer A B C j := by unfold transfer; positivity
  have hd (k : ℕ) : 0 ≤ (scale:ℝ) * d (wr v) k := by unfold d wr p; positivity
  have hp : ((scale:ℝ)*transfer A B C j) *
      (scale*d (wr v) (i+j) + scale*d (wr v) (back i j)) ≤ gain A B C v.w i j := by
    rw [gain,Nat.cast_mul,Nat.cast_add]
    exact mul_le_mul h1.2 (add_le_add h2.2 h3.2) (add_nonneg (hd _) (hd _)) (by positivity)
  have hm : (cost A B C v.w i j:ℝ) ≤ ((scale:ℝ)*transfer A B C j) *
      (scale*(if j ≤ i then 2*d (wr v) i else 0)) := by
    unfold cost
    split_ifs
    · rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,mul_left_comm (scale:ℝ) 2]
      exact mul_le_mul h1.1 (mul_le_mul_of_nonneg_left h4.1 (by norm_num)) (by positivity) ht
    · simp
  apply le_trans _ (sub_le_sub hp hm)
  unfold coef
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hi]
  exact le_of_eq (by ring)

lemma head_sum {A B C : ℕ} (v : Witness) (hC : 0 < C)
    (i : ℕ) (hi : 0 < wr v i) (J : ℕ) :
    (scale:ℝ)^2 * wr v i * row (transfer A B C) (wr v) i J ≤
      (sumN (gain A B C v.w i) J:ℝ) - sumN (cost A B C v.w i) J := by
  rw [row,mul_sum,sumN_cast,sumN_cast,← sum_sub_distrib]
  exact sum_le_sum fun k _ => oneTerm v hC (by omega) hi

lemma head_rem {A B C : ℕ} (v : Witness) (hC : 0 < C)
    (hN : 0 < v.N) (i : ℕ) (hi : 0 < wr v i)
    (hok : headOK v.N A B C v.K v.w i = true) :
    row (transfer A B C) (wr v) i (3*v.N) +
    (wr v v.N / wr v i) * (2*((A:ℝ)/C) / (3*(2*(v.N:ℝ))^2)) ≤ (v.K:ℝ)/scale := by
  simp only [headOK,Bool.and_eq_true,decide_eq_true_eq] at hok
  let P := sumN (gain A B C v.w i) (3*v.N)
  let M := sumN (cost A B C v.w i) (3*v.N)
  let D := remDen v.N C
  have hD : (D:ℝ) = C*(3*(2*(v.N:ℝ))^2) := by simp [D,remDen]
  have hDp : (0:ℝ) < D := by rw [hD]; positivity
  have hs := scale_pos
  have k : (P:ℝ)*D + (scale:ℝ)^2*wr v v.N*(2*A) ≤
      ((M:ℝ) + (scale:ℝ)*v.K*wr v i)*D := by
    unfold wr
    exact_mod_cast hok.2
  have e : (scale:ℝ)^2 * wr v i * ((wr v v.N / wr v i) *
      (2*((A:ℝ)/C) / (3*(2*(v.N:ℝ))^2))) * D =
      (scale:ℝ)^2 * wr v v.N * (2*A) := by
    rw [hD]
    field_simp
    ring
  have ek : (scale:ℝ)^2 * wr v i * ((v.K:ℝ)/scale) = (scale:ℝ)*v.K*wr v i := by
    field_simp
    ring
  apply (mul_le_mul_left (show 0 < (scale:ℝ)^2 * wr v i by positivity)).mp
  rw [mul_add,ek]
  apply (mul_le_mul_right hDp).mp
  rw [add_mul,e]
  have b : (scale:ℝ)^2 * wr v i * row (transfer A B C) (wr v) i (3*v.N) ≤ (P:ℝ)-M :=
    head_sum v hC i hi _
  linarith only [k,mul_le_mul_of_nonneg_right b hDp.le]

#print axioms head_rem
#print axioms wr_convex
end
end Area
