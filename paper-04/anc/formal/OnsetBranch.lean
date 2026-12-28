import OnsetBounds
import PivotBranch
import Mathlib.Data.Real.Sqrt

/- Quantitative data in the branch calculation. The quantities here
   are the two algebraic expressions in the paper. Identifying them
   with derivatives of a reduced analytic equation is a separate step. -/
namespace Onset.Branch
open Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem null_exists {ι : Type} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℝ} (h : N.det = 0) : ∃ v : ι → ℝ, v ≠ 0 ∧ N *ᵥ v = 0 := by
  have hni : ¬ Function.Injective N.mulVec := by
    intro hin
    have hu : IsUnit N := Matrix.mulVec_injective_iff_isUnit.mp hin
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det N).mp hu) h
  unfold Function.Injective at hni
  push_neg at hni
  obtain ⟨x,y,hx,hne⟩ := hni
  exact ⟨x-y, sub_ne_zero.mpr hne, by rw [Matrix.mulVec_sub,hx,sub_self]⟩

private theorem normalized_real {N : Mat} {m : ℕ → ℕ → Box} {a w : ℕ → ℤ}
    {r : ℝ} (hm : ∀ i j : I, Holds (m i j) (r * N i j))
    (hr : ∀ i : I, i.val ≠ 0 → 0 < (row m a w i).1)
    (hw : ∀ i : I, 0 < w i.val) (ha : a 0 = V) (hnz : ∃ v : Vect, v ≠ 0 ∧ N *ᵥ v = 0) :
    ∃ v : Vect, N *ᵥ v = 0 ∧ v 0 = 1 ∧ ∀ i : I, Holds (band a w i) ((V : ℝ) * v i) := by
  obtain ⟨q,hq0,hq⟩ := hnz
  have hn (i j : I) : Holds (m i j) ((r • N) i j) := by
    rw [smul_apply, smul_eq_mul]
    exact hm i j
  have err {v : Vect} (hv : N *ᵥ v = 0) :=
    weighted_error (N := r • N) hn hr hw ha (v := v)
      (by rw [Matrix.smul_mulVec_assoc,hv,smul_zero])
  have h0 : q 0 ≠ 0 := by
    intro h
    apply hq0
    funext i
    have hi := err hq i
    rw [h, zero_mul, sub_zero, abs_zero, zero_mul, abs_nonpos_iff] at hi
    exact (mul_eq_zero.mp hi).resolve_left (by norm_num [V])
  let v := (q 0)⁻¹ • q
  have hv : N *ᵥ v = 0 := by simp [v, Matrix.mulVec_smul, hq]
  have hv0 : v 0 = 1 := inv_mul_cancel₀ h0
  refine ⟨v,hv,hv0,?_⟩
  intro i
  have he := err hv i
  rw [hv0, one_mul, abs_one, one_mul] at he
  unfold band
  split
  · next h =>
    have hi : i = 0 := Fin.ext h
    subst i
    simp [Holds, fixed, hv0, ha]
  · simp only [Holds, Int.cast_add, Int.cast_sub]
    rw [abs_le] at he
    constructor
    · rw [sub_eq_add_neg, add_comm]
      exact le_sub_iff_add_le.mp he.1
    · rw [add_comm]
      exact sub_le_iff_le_add.mp he.2

theorem null_vectors {l : ℝ} (hl : Holds coupling ((T : ℝ) * l)) (hdet : (eisM l).det = 0) :
    ∃ ξ z : Vect, eisM l *ᵥ ξ = 0 ∧ (eisM l)ᵀ *ᵥ z = 0 ∧ ξ 0 = 1 ∧ z 0 = 1 ∧
      (∀ i : I, Holds (band X R i) ((V : ℝ) * ξ i)) ∧
      (∀ i : I, Holds (band Z P i) ((V : ℝ) * z i)) := by
  have er := null_exists (N := eisM l) hdet
  have el := null_exists (N := (eisM l)ᵀ) ((det_transpose (eisM l)).trans hdet)
  obtain ⟨ξ,hξ,hξ0,hx⟩ := normalized_real (N := eisM l) (M_ok hl) right_faces
    (by decide) (by decide) er
  obtain ⟨z,hz,hz0,he⟩ := normalized_real (N := (eisM l)ᵀ) (m := fun i j => M j i)
    (fun i j => M_ok hl j i) left_faces (by decide) (by decide) el
  exact ⟨ξ,z,hξ,hz,hξ0,hz0,hx,he⟩

theorem coefficient_bounds {l : ℝ} {ξ z : Vect} (hl : Holds coupling ((T : ℝ) * l))
    (hx : ∀ j : I, Holds (band X R j) ((V : ℝ) * ξ j))
    (hz : ∀ i : I, Holds (band Z P i) ((V : ℝ) * z i)) :
    (-191490 / 100000 < slopeAt ξ z ∧ slopeAt ξ z < -191488 / 100000) ∧
    (91270 / 100000 < cubicAt l ξ z ∧ cubicAt l ξ z < 91271 / 100000) ∧
    (144846 / 100000 < Real.sqrt (-slopeAt ξ z / cubicAt l ξ z) ∧
      Real.sqrt (-slopeAt ξ z / cubicAt l ξ z) < 144847 / 100000) := by
  have ha := unscale (by decide) slope_bounds (slope_ok hx hz)
  have hb := unscale (by decide) cubic_bounds (cubic_ok hl hx hz)
  norm_num [V] at ha hb
  have ha' : slopeAt ξ z < 0 := lt_of_le_of_lt ha.2 (by norm_num)
  have hb' : 0 < cubicAt l ξ z := lt_of_lt_of_le (by norm_num) hb.1
  refine Gap.Pivot.amplitude_bounds ?_ ?_ (Real.sqrt_nonneg _) ?_
  · norm_num
    exact ha
  · norm_num
    exact hb
  · rw [Real.sq_sqrt (div_nonneg (neg_nonneg.mpr ha'.le) hb'.le), mul_div_cancel₀ _ hb'.ne']

theorem branch_data {l : ℝ} (hl : 11562336601 / 10000000000 < l)
    (hu : l < 11562336602 / 10000000000) (hdet : (eisM l).det = 0) :
    ∃ ξ z : Vect, eisM l *ᵥ ξ = 0 ∧ (eisM l)ᵀ *ᵥ z = 0 ∧ ξ 0 = 1 ∧ z 0 = 1 ∧
      (∀ i : I, (i.val < 5 → 0 < ξ i) ∧ (5 ≤ i.val → ξ i < 0)) ∧
      (-191490 / 100000 < slopeAt ξ z ∧ slopeAt ξ z < -191488 / 100000) ∧
      (91270 / 100000 < cubicAt l ξ z ∧ cubicAt l ξ z < 91271 / 100000) ∧
      (144846 / 100000 < Real.sqrt (-slopeAt ξ z / cubicAt l ξ z) ∧
        Real.sqrt (-slopeAt ξ z / cubicAt l ξ z) < 144847 / 100000) := by
  have h : Holds coupling ((T : ℝ) * l) := by
    norm_num [Holds,coupling,T]
    constructor <;> linarith
  obtain ⟨ξ,z,hξ,hz,hξ0,hz0,hx,he⟩ := null_vectors h hdet
  refine ⟨ξ,z,hξ,hz,hξ0,hz0,?_,coefficient_bounds h hx he⟩
  intro i
  have hv : 0 ≤ (V : ℝ) := by norm_num [V]
  constructor
  · intro hi
    apply pos_of_mul_pos_right _ hv
    exact lt_of_lt_of_le (by exact_mod_cast (signs i).1 hi) (hx i).1
  · intro hi
    apply lt_of_mul_lt_mul_left _ hv
    rw [mul_zero]
    exact lt_of_le_of_lt (hx i).2 (by exact_mod_cast (signs i).2 hi)

#print axioms null_vectors
#print axioms coefficient_bounds
#print axioms branch_data
end
end Onset.Branch
