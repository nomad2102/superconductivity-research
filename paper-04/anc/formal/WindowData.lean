import SeparationBridge
import Pivot

/- A single rational witness for the whole closed interval [0,1.157].
   The integer endpoint computations are evaluated by kernel reduction. -/
namespace Gap.Window
open Finset Separation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def P (i : I) : ℤ := [1000,315,230,135,90,60,40,30].getD i.val 0
def R (i : I) : ℤ := [1000,405,170,90,70,60,50,40].getD i.val 0
def U (i : I) : ℤ := [5334,1767,1046,730,548,454,367,272].getD i.val 0
def V (i : I) : ℤ := [184,492,691,807,876,910,938,964].getD i.val 0
def W (i : I) : ℤ := [983,871,723,590,481,414,345,263].getD i.val 0

def high : ℕ := 57850
def bare (i : I) : ℤ := common * (2 * (i.val : ℤ) + 1)
def budget (n : ℕ) (i : I) : ℤ := 1000 * bare i + sum8 (fun j => b n i j * V j)
def cost (n : ℕ) (j : I) : ℤ := sum8 (fun i => P i * R i * b n i j)
def extra (n : ℕ) (j : I) : ℤ :=
  if j = 0 then 0 else (P j * mass n j * R j + cost n j) * (R j)^2

def verify (n : ℕ) : Prop :=
  (∀ i j, 0 ≤ b n i j) ∧
  (∀ i, 1000 * sum8 (fun j => |a n i j|) ≤ bare i * U i) ∧
  100 * sum8 (fun j => |a n 0 j| * W j) ≤ 251 * budget n 0 ∧
  (∀ j, j ≠ 0 → sum8 (fun i => |a n i j| * P i) < mass n j * P j) ∧
  (∀ i, i ≠ 0 → 1000 * sum8 (fun j => |a n i j| * R j) < budget n i * R i) ∧
  2000000 * cost n 0 + 15 * sum8 (extra n) < 2000000000000 * mass n 0

theorem checked : verify 0 ∧ verify high := by
  unfold verify
  decide

theorem vector_checks : ∀ i, 0 < P i ∧ 0 < R i ∧ 0 ≤ V i ∧ 0 ≤ W i ∧
    (V i)^2 * (1000000 + (U i)^2) ≤ 1000000000000 ∧
    1000000 * (U i)^2 ≤ (W i)^2 * (1000000 + (U i)^2) := by decide

def val (f : I → ℤ) (i : I) : ℝ := (f i : ℝ) / 1000
def D (l : ℝ) := diag eisD (eisB l)
def E (l : ℝ) (i : I) := eisD i + applyRow (eisB l) (val V) i
def C (l : ℝ) := pivotCost (val P) (val R) (eisB l)
def F (l : ℝ) (j : I) :=
  (val P j * D l j * val R j + C l j) * (val R j)^2
def margin (l : ℝ) : ℝ := D l 0 - C l 0 - 15/2 * ∑ j ∈ univ.erase 0, F l j

structure Conditions (l : ℝ) : Prop where
  normal : ∀ i j, 0 ≤ eisB l i j
  rough : ∀ i, (∑ j, |eisA l i j|) ≤ eisD i * val U i
  tight : (∑ j, |eisA l 0 j| * val W j) ≤ E l 0 * (251/100)
  col : ∀ j, j ≠ 0 → (∑ i, |eisA l i j| * val P i) < D l j * val P j
  row : ∀ i, i ≠ 0 → (∑ j, |eisA l i j| * val R j) < E l i * val R i
  good : 0 < margin l

lemma vector_real (i : I) : 0 < val P i ∧ 0 < val R i ∧
    0 ≤ val V i ∧ 0 ≤ val W i ∧
    (val V i)^2 * (1 + (val U i)^2) ≤ 1 ∧
    (val U i)^2 ≤ (val W i)^2 * (1 + (val U i)^2) := by
  obtain ⟨p,r,v,w,h,k⟩ := vector_checks i
  have h' := (Int.cast_le (R := ℝ)).mpr h
  have k' := (Int.cast_le (R := ℝ)).mpr k
  push_cast at h' k'
  unfold val
  exact ⟨div_pos (Int.cast_pos.mpr p) (by norm_num),
    div_pos (Int.cast_pos.mpr r) (by norm_num),
    div_nonneg (Int.cast_nonneg.mpr v) (by norm_num),
    div_nonneg (Int.cast_nonneg.mpr w) (by norm_num),
    by linarith only [h'],by linarith only [k']⟩

lemma cast_bare (i : I) : (bare i : ℝ) = (common : ℝ) * eisD i := by
  unfold bare eisD
  push_cast
  rfl

lemma cast_budget (n : ℕ) (i : I) :
    (budget n i : ℝ) = common * (1000 : ℝ) * E (point n) i := by
  unfold budget E applyRow
  rw [Int.cast_add,Int.cast_mul,cast_bare,sum8_cast,mul_add,mul_sum]
  congr 1
  · norm_num
    ring
  apply sum_congr rfl
  intro j _
  rw [Int.cast_mul,cast_b]
  unfold val
  ring

lemma cast_cost (n : ℕ) (j : I) : (cost n j : ℝ) =
    (common : ℝ) * 1000000 * C (point n) j := by
  unfold cost C pivotCost
  rw [sum8_cast,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul,Int.cast_mul,cast_b]
  unfold val
  ring

lemma cast_extra (n : ℕ) : (sum8 (extra n) : ℝ) =
    (common : ℝ) * 1000000000000 * ∑ j ∈ univ.erase 0, F (point n) j := by
  rw [sum8_cast,← add_sum_erase univ _ (mem_univ (0 : I))]
  simp only [extra,if_true,Int.cast_zero,zero_add,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [if_neg (mem_erase.mp hj).1,Int.cast_mul,Int.cast_add,Int.cast_mul,
    Int.cast_mul,Int.cast_pow,cast_cost,cast_mass]
  unfold F D val
  ring

lemma abs_cast (n : ℕ) (i j : I) : ((|a n i j| : ℤ) : ℝ) =
    (common : ℝ) * |eisA (point n) i j| := by
  rw [Int.cast_abs,cast_a,abs_mul,abs_of_pos common_pos]

lemma weighted_cast (f : I → ℤ) (v : I → ℤ) (u : I → ℝ)
    (h : ∀ i, ((|f i| : ℤ) : ℝ) = (common : ℝ) * |u i|) :
    ((sum8 fun i => |f i| * v i : ℤ) : ℝ) =
      (common : ℝ) * 1000 * ∑ i, |u i| * val v i := by
  rw [sum8_cast,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul,h]
  unfold val
  ring

lemma endpoint (n : ℕ) (check : verify n) : Conditions (point n) := by
  obtain ⟨hb, hu, hg, hc, hr, hm⟩ := check
  constructor
  · intro i j
    have h := (Int.cast_nonneg (R := ℝ)).mpr (hb i j)
    rw [cast_b] at h
    exact nonneg_of_mul_nonneg_right h common_pos
  · intro i
    have h := (Int.cast_le (R := ℝ)).mpr (hu i)
    rw [Int.cast_mul,sum8_cast,Int.cast_mul,cast_bare] at h
    simp only [abs_cast,← mul_sum] at h
    norm_num only [Int.cast_ofNat] at h
    apply (mul_le_mul_iff_of_pos_left common_pos).mp
    unfold val
    linarith only [h]
  · have h := (Int.cast_le (R := ℝ)).mpr hg
    rw [Int.cast_mul,weighted_cast _ _ _ (abs_cast n 0),Int.cast_mul,cast_budget] at h
    norm_num only [Int.cast_ofNat] at h
    apply (mul_le_mul_iff_of_pos_left common_pos).mp
    linarith only [h]
  · intro j hj
    have h := (Int.cast_lt (R := ℝ)).mpr (hc j hj)
    rw [weighted_cast (fun i => a n i j) P (fun i => eisA (point n) i j)
      (fun i => abs_cast n i j),Int.cast_mul,cast_mass] at h
    apply (mul_lt_mul_iff_of_pos_left common_pos).mp
    change _ < (common : ℝ) * (diag eisD (eisB (point n)) j * ((P j : ℝ)/1000))
    linarith only [h]
  · intro i hi
    have h := (Int.cast_lt (R := ℝ)).mpr (hr i hi)
    rw [Int.cast_mul,weighted_cast _ _ _ (abs_cast n i),Int.cast_mul,cast_budget] at h
    norm_num only [Int.cast_ofNat] at h
    apply (mul_lt_mul_iff_of_pos_left common_pos).mp
    change _ < (common : ℝ) * (E (point n) i * ((R i : ℝ)/1000))
    linarith only [h]
  · have h := (Int.cast_lt (R := ℝ)).mpr hm
    rw [Int.cast_add,Int.cast_mul,cast_cost,Int.cast_mul,cast_extra,Int.cast_mul,cast_mass] at h
    norm_num only [Int.cast_ofNat] at h
    apply (mul_lt_mul_iff_of_pos_left common_pos).mp
    unfold margin D
    linarith only [h]

#print axioms checked
#print axioms vector_checks
#print axioms endpoint
end
end Gap.Window
