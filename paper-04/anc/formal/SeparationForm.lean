import SeparationCert
import SeparationBridge
import SeparationSupport
import Dominance

/- A rounded Gram factor leaves a strictly diagonally dominant symmetric
   remainder. Every check concerns integers. The form identities below
   transfer the result to the real residual at the endpoints. -/
namespace Gap.Separation
open Finset Dominance
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def liftM (Y : I → I → ℤ) (i j : I) : ℝ := Y i j

lemma form_add (A B : I → I → ℝ) (x : I → ℝ) :
    form (fun i j => A i j + B i j) x = form A x + form B x := by
  simp only [form, add_mul, sum_add_distrib]

lemma form_sym (A : I → I → ℝ) (u : ℝ) (x : I → ℝ) :
    form (fun i j => u * (A i j + A j i)) x = ∑ i, 2*u*x i*applyRow A x i := by
  have ht : (∑ i, ∑ j, u * A j i * x i * x j) = form (fun i j => u * A i j) x := by
    rw [sum_comm]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => ?_))
    ring
  simp only [form, mul_add, add_mul, sum_add_distrib]
  rw [ht]
  unfold form applyRow
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl (fun j _ => by ring)

lemma form_outer (A B : I → I → ℝ) (w x : I → ℝ) :
    form (fun i j => ∑ k, w k * A k i * B k j) x =
      ∑ k, w k * applyRow A x k * applyRow B x k := by
  unfold form
  simp only [sum_mul]
  rw [show (∑ i, ∑ j, ∑ k, w k * A k i * B k j * x i * x j) =
      ∑ i, ∑ k, ∑ j, w k * A k i * B k j * x i * x j by
        exact sum_congr rfl (fun i _ => sum_comm), sum_comm]
  apply sum_congr rfl
  intro k _
  unfold applyRow
  rw [mul_sum _ _ (w k), sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [mul_sum]
  exact sum_congr rfl (fun j _ => by ring)

lemma form_products (A B : I → I → ℝ) (w x : I → ℝ) :
    form (fun i j => ∑ k, w k * (2 * A k i * B k j + 2 * B k i * A k j -
      A k i * A k j)) x =
    ∑ k, w k * (4 * applyRow A x k * applyRow B x k - (applyRow A x k)^2) := by
  have he : (fun i j => ∑ k, w k * (2 * A k i * B k j + 2 * B k i * A k j -
      A k i * A k j)) = (fun i j =>
        ((∑ k, (2*w k) * A k i * B k j) + (∑ k, (2*w k) * B k i * A k j)) +
        ∑ k, (-w k) * A k i * A k j) := by
    funext i j
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun k _ => by ring)
  rw [he, form_add, form_add, form_outer, form_outer, form_outer,
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun k _ => by ring)

lemma form_minus (Y R : I → I → ℤ) (x : I → ℝ) :
    form (liftM (fun i j => Y i j - sum8 (fun k => R k i * R k j))) x ≤
      form (liftM Y) x := by
  have he : liftM (fun i j => Y i j - sum8 (fun k => R k i * R k j)) =
      (fun i j => liftM Y i j + ∑ k, (-1 : ℝ) * liftM R k i * liftM R k j) := by
    funext i j
    simp [liftM, sum8_cast, sub_eq_add_neg, sum_neg_distrib]
  rw [he, form_add, form_outer]
  refine add_le_of_nonpos_right (sum_nonpos fun k _ => ?_)
  rw [mul_assoc, ← sq]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

lemma row_pos {Y : I → I → ℤ} (hs : ∀ i j, Y i j = Y j i)
    (hr : StrictRows Y) (x : I → ℝ) (hx : x ≠ 0) : 0 < form (liftM Y) x := by
  apply Dominance.positive (fun i j => by simp only [liftM, hs i j]) _ x hx
  intro i
  have h : (sum8 (fun j => |Y i j|) : ℝ) < 2 * (Y i i : ℝ) := by
    exact_mod_cast hr i
  rw [sum8_cast] at h
  simp only [Int.cast_abs] at h
  exact sub_pos.mpr h

theorem gram_pos {n m e : ℕ} {w : I → ℤ} {R : I → I → ℤ}
    (hr : StrictRows (remainder n m e w R))
    (x : I → ℝ) (hx : x ≠ 0) : 0 < form (liftM (gram n m e w)) x := by
  refine lt_of_lt_of_le (row_pos ?_ hr x hx) (form_minus (gram n m e w) R x)
  intro i j
  unfold remainder gram
  rw [add_comm (M e i j)]
  congr 1
  · congr 2
    funext k
    ring
  · congr 1
    funext k
    ring

lemma norm_M (e : ℕ) (x : I → ℝ) (i : I) :
    applyRow (liftM (M e)) x i =
      (common : ℝ) * residual eisD (eisA (point e)) (eisB (point e)) x i := by
  simp only [applyRow, liftM, M, Int.cast_sub, apply_ite Int.cast, Int.cast_zero,
    cast_a, cast_mass, sub_mul, sum_sub_distrib]
  simp [residual, applyRow, ite_mul, mul_sub, mul_sum, mul_assoc]

def center (n m : ℕ) (x : I → ℝ) (i : I) :=
  (residual eisD (eisA (point n)) (eisB (point n)) x i +
   residual eisD (eisA (point m)) (eisB (point m)) x i) / 2

lemma norm_P (n m : ℕ) (x : I → ℝ) (i : I) :
    applyRow (liftM (P n m)) x i = 2 * (common : ℝ) * center n m x i := by
  have h : applyRow (liftM (P n m)) x i =
      applyRow (liftM (M n)) x i + applyRow (liftM (M m)) x i := by
    simp only [applyRow, liftM, P, Int.cast_add, add_mul, sum_add_distrib]
  rw [h, norm_M, norm_M]
  unfold center
  ring

def cap (g : I → ℤ) (i : I) : ℝ := vec g i / grid
def upperD (g w : I → ℤ) (i : I) : ℝ :=
  (grid : ℝ)^2 / (vec w i * (cap g i)^2)

lemma grid_pos : 0 < (grid : ℝ) := by norm_num [grid]

lemma cap_pos {m : ℕ} {g w : I → ℤ} (hw : WeightOK m g w) (i : I) : 0 < cap g i :=
  div_pos (by unfold vec; exact_mod_cast (hw i).2.1) grid_pos

lemma upperD_le {m : ℕ} {g w : I → ℤ} (hw : WeightOK m g w) (i : I) :
    diag eisD (eisB (point m)) i ≤ upperD g w i := by
  have ht : 0 < vec w i := by unfold vec; exact_mod_cast (hw i).1
  have h : vec w i * (mass m i : ℝ) * (vec g i)^2 ≤ (common : ℝ) * (grid : ℝ)^4 := by
    unfold vec
    exact_mod_cast (hw i).2.2
  rw [cast_mass] at h
  unfold upperD
  rw [le_div_iff₀ (mul_pos ht (sq_pos_of_pos (cap_pos hw i)))]
  unfold cap
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos grid_pos)]
  apply (mul_le_mul_iff_of_pos_left common_pos).mp
  linarith only [h]

theorem endpoint_pos {n m e : ℕ} {w g : I → ℤ} {R : I → I → ℤ}
    (hw : WeightOK m g w) (hr : StrictRows (remainder n m e w R))
    (x : I → ℝ) (hx : x ≠ 0) :
    0 < tangent eisD (upperD g w) (cap g) (center n m) (eisA (point e)) (eisB (point e)) x := by
  have h := gram_pos hr x hx
  have he : liftM (gram n m e w) = (fun i j =>
      (2 * (common : ℝ) * (grid : ℝ)^2 * (liftM (M e) i j + liftM (M e) j i)) +
      ∑ k, vec w k * (2 * liftM (P n m) k i * liftM (M e) k j +
        2 * liftM (M e) k i * liftM (P n m) k j - liftM (P n m) k i * liftM (P n m) k j)) := by
    funext i j
    simp only [gram, liftM, vec, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_pow,
      Int.cast_ofNat, sum8_cast]
  rw [he, form_add, form_sym, form_products, ← sum_add_distrib] at h
  have hc := common_pos
  have hg := grid_pos
  apply (mul_pos_iff_of_pos_left (show 0 < 4 * (common : ℝ)^2 * (grid : ℝ)^2 by positivity)).mp
  unfold tangent
  rw [mul_sum]
  refine lt_of_lt_of_eq h (sum_congr rfl ?_)
  intro i _
  have hp := cap_pos hw i
  rw [norm_P, norm_M]
  unfold upperD
  field_simp
  ring

#print axioms gram_pos
#print axioms endpoint_pos
end
end Gap.Separation
