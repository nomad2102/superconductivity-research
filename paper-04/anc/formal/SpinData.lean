import Window

/- Row and column comparisons on [0,2] for the contraction proof.
   The comparison includes the frozen column, which makes it stronger. -/
namespace Gap.SpinBounds
open Finset Separation
open Window (mix mix_le mix_lt mix_mul mix_id mix_sum mul_mix mix_add
  const_add_mix lineA lineB lineD sum_bound val D weighted_cast bare cast_bare abs_cast)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def V (i : I) : ℤ := [0,290,460,590,700,790,860,910].getD i.val 0
def R (i : I) : ℤ := [1,100,59,36,22,15,10,7].getD i.val 0
def G (i : I) : ℤ := [10000,3250,1925,1345,1008,773,589,430].getD i.val 0
def budget (n : ℕ) (i : I) : ℤ :=
  1000 * bare i + sum8 (fun j => b n i j * V j)
def verify (n : ℕ) : Prop :=
  (∀ i j, 0 ≤ b n i j) ∧
  (∀ i, 1000 * sum8 (fun j => |a n i j|) ≤ bare i * G i) ∧
  (∀ j, j ≠ 0 → sum8 (fun i => |a n i j| * R i) < mass n j * R j) ∧
  (∀ i, i ≠ 0 → 10000 * sum8 (fun j => max |a n i j| (b n i j) * R j)
    ≤ 9 * budget n i * R i)

theorem checks : verify 0 ∧ verify 100000 := by unfold verify; decide
theorem vec_checks : ∀ i, 0 < R i ∧ 0 ≤ V i ∧
    (V i)^2 * (1000000 + (G i)^2) ≤ 1000000000000 := by decide

def E (l : ℝ) (i : I) := eisD i + applyRow (eisB l) (val V) i
def K (l : ℝ) (i j : I) := max |eisA l i j| (eisB l i j)

structure Valid (l : ℝ) : Prop where
  normal : ∀ i j, 0 ≤ eisB l i j
  rough : ∀ i, (∑ j, |eisA l i j|) ≤ eisD i * val G i
  col : ∀ j, j ≠ 0 → (∑ i, |eisA l i j| * vec R i) < D l j * vec R j
  row : ∀ i, i ≠ 0 → (∑ j, K l i j * vec R j) ≤ (9/10) * E l i * vec R i

lemma d_pos (i : I) : 0 < eisD i := by unfold eisD; positivity
lemma r_pos (i : I) : 0 < vec R i := Int.cast_pos.mpr (vec_checks i).1
lemma r_zero : vec R 0 = 1 := by rw [vec,show R 0 = 1 by decide];norm_num
lemma v_nonneg (i : I) : 0 ≤ val V i :=
  div_nonneg (Int.cast_nonneg.mpr (vec_checks i).2.1) (by norm_num)
lemma v_zero : val V 0 = 0 := by rw [Window.val,show V 0 = 0 by decide];norm_num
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
  unfold Window.val
  ring

lemma cast_max (n : ℕ) (i : I) :
    ((sum8 fun j => max |a n i j| (b n i j) * R j : ℤ) : ℝ) =
      (common : ℝ) * ∑ j, K (point n) i j * vec R j := by
  rw [sum8_cast,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Int.cast_mul,Int.cast_max,abs_cast,cast_b,
    ← mul_max_of_nonneg _ _ common_pos.le,mul_assoc]
  rfl

lemma endpoint (n : ℕ) (check : verify n) : Valid (point n) := by
  obtain ⟨hb, hu, hc, hr⟩ := check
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
    unfold Window.val
    linarith only [h]
  · intro j hj
    have h := (Int.cast_lt (R := ℝ)).mpr (hc j hj)
    rw [sum8_cast,Int.cast_mul,cast_mass] at h
    simp only [Int.cast_mul,abs_cast,mul_assoc,← mul_sum] at h
    exact (mul_lt_mul_iff_of_pos_left common_pos).mp h
  · intro i hi
    have h := (Int.cast_le (R := ℝ)).mpr (hr i hi)
    rw [Int.cast_mul,cast_max,Int.cast_mul,Int.cast_mul,cast_budget] at h
    norm_num only [Int.cast_ofNat] at h
    apply (mul_le_mul_iff_of_pos_left common_pos).mp
    change _ ≤ (common : ℝ) * ((9 / 10) * E (point n) i * (R i : ℝ))
    linarith only [h]

lemma k_bound {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (a b : ℝ) (i j : I) :
    K (mix s a b) i j ≤ mix s (K a i j) (K b i j) := by
  unfold K
  rw [lineA,lineB]
  apply max_le
  · refine le_trans ?_ (mix_le hs (le_max_left _ _) (le_max_left _ _))
    unfold mix
    refine (abs_add _ _).trans ?_
    rw [abs_mul, abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
  · exact mix_le hs (le_max_right _ _) (le_max_right _ _)

theorem combine {a b s : ℝ} (ha : Valid a) (hb : Valid b)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : Valid (mix s a b) := by
  constructor
  · intro i j
    rw [lineB,← mix_id s 0]
    exact mix_le hs (ha.normal i j) (hb.normal i j)
  · intro i
    simp_rw [lineA]
    have h := sum_bound hs (eisA a i) (eisA b i) (fun _ => 1) (fun _ => zero_le_one)
    simp only [mul_one] at h
    exact h.trans ((mix_le hs (ha.rough i) (hb.rough i)).trans_eq (mix_id _ _))
  · intro j hj
    simp_rw [lineA,lineD,mix_mul]
    exact (sum_bound hs (fun i => eisA a i j) (fun i => eisA b i j) (vec R)
      (fun i => (r_pos i).le)).trans_lt (mix_lt hs (ha.col j hj) (hb.col j hj))
  · intro i hi
    have he : E (mix s a b) i = mix s (E a i) (E b i) := by
      unfold E applyRow
      simp_rw [lineB,mix_mul,mix_sum,const_add_mix]
    rw [he,mul_mix,mix_mul]
    refine le_trans ?_ (mix_le hs (ha.row i hi) (hb.row i hi))
    rw [← mix_sum]
    apply sum_le_sum
    intro j _
    rw [← mix_mul]
    exact mul_le_mul_of_nonneg_right (k_bound hs a b i j) (r_pos j).le

theorem all_valid {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 2) : Valid l := by
  have h : l/2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,by linarith⟩
  have hh := combine (endpoint 0 checks.1) (endpoint 100000 checks.2) h
  rwa [show mix (l/2) (point 0) (point 100000) = l by
    unfold point mix; push_cast; ring] at hh

lemma lower {l : ℝ} (h : Valid l) (i : I) :
    (val V i)^2 * ((eisD i)^2 + (∑ j, |eisA l i j|)^2) ≤ (eisD i)^2 := by
  have hh := (Int.cast_le (R := ℝ)).mpr (vec_checks i).2.2
  push_cast at hh
  have hv : (val V i)^2 * (1 + (val G i)^2) ≤ 1 := by
    unfold Window.val
    linarith only [hh]
  have ha := pow_le_pow_left (sum_nonneg (fun j _ => abs_nonneg _)) (h.rough i) 2
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (val V i)),
    mul_le_mul_of_nonneg_left hv (sq_nonneg (eisD i))]

#print axioms checks
#print axioms all_valid
#print axioms lower
end
end Gap.SpinBounds
