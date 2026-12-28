import CutoffModel
import Window

/- Exact endpoint checks for the additional truncations of Table 1.
   Coordinates of comparison vectors use integer millionths. -/
namespace Gap.Grid
open Finset Cutoff
open Onset (sumTo sumTo_eq)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {n : ℕ} [NeZero n]
abbrev I (n : ℕ) := Fin n
abbrev Z (n : ℕ) := Fin n → ℤ

def total (f : Z n) : ℤ := sumTo (fun i => if h : i < n then f ⟨i,h⟩ else 0) n
omit [NeZero n] in
lemma cast_total (f : Z n) : (total f : ℝ) = ∑ i, (f i : ℝ) := by
  rw [total,sumTo_eq,← Fin.sum_univ_eq_sum_range,Int.cast_sum]
  simp

def L : ℤ := 1000000
def common : ℤ := 100 * (S : ℤ)
def val (u : Z n) (i : I n) : ℝ := (u i : ℝ) / 1000000
def point (t : ℕ) : ℝ := t/100
def bare (i : I n) : ℤ := common * (2 * (i.val : ℤ) + 1)
def a (c t : ℕ) (i j : I n) : ℤ :=
  (t : ℤ) * (near i j + far i j) - if j.val < c then 40 * (S : ℤ) else 0
def b (t : ℕ) (i j : I n) : ℤ := (t : ℤ) * (near i j - far i j)
def mass (t : ℕ) (i : I n) := bare i + total (b t i)
def budget (t : ℕ) (v : Z n) (i : I n) := L * bare i + total (fun j => b t i j * v j)
def E (l : ℝ) (v : Z n) (i : I n) := d i + applyRow (B l) (val v) i
def D (l : ℝ) (i : I n) := diag d (B l) i

def BoxOK (u v w : Z n) : Prop :=
  ∀ i, 0 ≤ v i ∧ 0 ≤ w i ∧ (v i)^2 * (L^2 + (u i)^2) ≤ L^4 ∧
    L^2 * (u i)^2 ≤ (w i)^2 * (L^2 + (u i)^2)
instance (u v w : Z n) : Decidable (BoxOK u v w) := by unfold BoxOK; infer_instance

def BoxReal (u v w : Z n) : Prop :=
  ∀ i, 0 ≤ val v i ∧ 0 ≤ val w i ∧ (val v i)^2 * (1 + (val u i)^2) ≤ 1 ∧
    (val u i)^2 ≤ (val w i)^2 * (1 + (val u i)^2)

omit [NeZero n] in
lemma box_real {u v w : Z n} (h : BoxOK u v w) : BoxReal u v w := by
  intro i
  obtain ⟨hv,hw,hl,hr⟩ := h i
  have hl' := (Int.cast_le (R := ℝ)).mpr hl
  have hr' := (Int.cast_le (R := ℝ)).mpr hr
  unfold L at hl' hr'
  push_cast at hl' hr'
  unfold val
  exact ⟨div_nonneg (Int.cast_nonneg.mpr hv) (by norm_num),
    div_nonneg (Int.cast_nonneg.mpr hw) (by norm_num),
    by linarith only [hl'],by linarith only [hr']⟩

lemma common_pos : 0 < (common : ℝ) := by norm_num [common,S]

lemma cast_a (hn : n ≤ 32) (c t : ℕ) (i j : I n) :
    (a c t i j : ℝ) = (common : ℝ) * A c (point t) i j := by
  unfold A common a
  push_cast
  rw [mul_assoc _ (S : ℝ),mul_sub (S : ℝ),mul_add (S : ℝ),scale_near hn,scale_far hn]
  unfold point
  split_ifs <;> push_cast <;> ring

lemma cast_b (hn : n ≤ 32) (t : ℕ) (i j : I n) :
    (b t i j : ℝ) = (common : ℝ) * B (point t) i j := by
  unfold b B common
  push_cast
  rw [mul_assoc _ (S : ℝ),mul_sub (S : ℝ),scale_near hn,scale_far hn]
  unfold point
  ring

omit [NeZero n] in
lemma cast_bare (i : I n) : (bare i : ℝ) = (common : ℝ) * d i := by
  unfold bare d
  push_cast
  rfl

lemma cast_mass (hn : n ≤ 32) (t : ℕ) (i : I n) :
    (mass t i : ℝ) = (common : ℝ) * D (point t) i := by
  unfold mass D diag
  rw [Int.cast_add,cast_bare,cast_total,mul_add,mul_sum]
  simp only [cast_b hn]

lemma cast_budget (hn : n ≤ 32) (t : ℕ) (v : Z n) (i : I n) :
    (budget t v i : ℝ) = common * (1000000 : ℝ) * E (point t) v i := by
  unfold budget E applyRow
  rw [Int.cast_add,Int.cast_mul,cast_bare,cast_total,mul_add,mul_sum]
  congr 1
  · norm_num [L]
    ring
  apply sum_congr rfl
  intro j _
  rw [Int.cast_mul,cast_b hn]
  unfold val
  ring

lemma abs_cast (hn : n ≤ 32) (c t : ℕ) (i j : I n) :
    ((|a c t i j| : ℤ) : ℝ) = (common : ℝ) * |A c (point t) i j| := by
  rw [Int.cast_abs,cast_a hn,abs_mul,abs_of_pos common_pos]

lemma weighted_cast (f : Z n) (v : Z n) (u : I n → ℝ)
    (h : ∀ i, ((|f i| : ℤ) : ℝ) = (common : ℝ) * |u i|) :
    ((total fun i => |f i| * v i : ℤ) : ℝ) =
      (common : ℝ) * 1000000 * ∑ i, |u i| * val v i := by
  rw [cast_total,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul,h]
  unfold val
  ring

def Shared (c t : ℕ) (p u : Z n) : Prop :=
  (∀ i j : I n, 0 ≤ b t i j) ∧
  (∀ i, L * total (fun j => |a c t i j|) ≤ bare i * u i) ∧
  (∀ j, j ≠ 0 → total (fun i => |a c t i j| * p i) < mass t j * p j)

instance (c t : ℕ) (p u : Z n) : Decidable (Shared c t p u) := by unfold Shared; infer_instance

structure Bounds (c : ℕ) (l : ℝ) (p u : Z n) : Prop where
  normal : ∀ i j : I n, 0 ≤ B l i j
  rough : ∀ i, (∑ j, |A c l i j|) ≤ d i * val u i
  col : ∀ j, j ≠ 0 → (∑ i, |A c l i j| * val p i) < D l j * val p j

lemma shared_cast (hn : n ≤ 32) {c t : ℕ} {p u : Z n} (hh : Shared c t p u) :
    Bounds c (point t) p u := by
  obtain ⟨hb,hu,hc⟩ := hh
  constructor
  · intro i j
    have h := (Int.cast_nonneg (R := ℝ)).mpr (hb i j)
    rw [cast_b hn] at h
    exact nonneg_of_mul_nonneg_right h common_pos
  · intro i
    have h := (Int.cast_le (R := ℝ)).mpr (hu i)
    rw [Int.cast_mul,cast_total,Int.cast_mul,cast_bare] at h
    simp only [abs_cast hn,← mul_sum] at h
    norm_num only [L,Int.cast_ofNat] at h
    apply (mul_le_mul_iff_of_pos_left common_pos).mp
    unfold val
    linarith only [h]
  · intro j hj
    have h := (Int.cast_lt (R := ℝ)).mpr (hc j hj)
    rw [weighted_cast (fun i => a c t i j) p (fun i => A c (point t) i j)
      (fun i => abs_cast hn c t i j),Int.cast_mul,cast_mass hn] at h
    apply (mul_lt_mul_iff_of_pos_left common_pos).mp
    change _ < (common : ℝ) * (D (point t) j * ((p j : ℝ)/1000000))
    linarith only [h]

#print axioms box_real
#print axioms shared_cast
end
end Gap.Grid