import OnsetBranchData
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- A posteriori enclosure of a normalized null vector. If one component
   violates its bound, rescale the error until its largest weighted
   component lies on a positive face of the error box. The corresponding
   row is strictly positive even after adding the scaled residual. -/
namespace Onset.Branch
open Matrix Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev I := Fin 8
abbrev Mat := Matrix I I ℝ
abbrev Vect := I → ℝ

variable {m : ℕ → ℕ → Box} {a w : ℕ → ℤ} {N : Mat}

theorem face_positive (hm : ∀ i j : I, Holds (m i j) (N i j))
    (hr : ∀ i : I, i.val ≠ 0 → 0 < (row m a w i).1)
    (i : I) (hi : i ≠ 0) {d : Vect} (hd : ∀ j : I, |d j| ≤ w j)
    (hd0 : d 0 = 0) (hdi : d i = w i) {u : ℝ} (hu : |u| ≤ 1) :
    0 < (∑ j, N i j * d j) + u * ∑ j, N i j * a j.val := by
  have hf (j : I) : Holds (face w i j) (d j) := by
    unfold face
    split
    · next he =>
      have he' : j = 0 := Fin.ext he
      subst j
      rw [hd0]
      simp [Holds, fixed]
    · split
      · next he =>
        have he' : i = j := Fin.ext he
        subst j
        rw [hdi]
        exact fixed_ok _
      · simpa [Holds] using abs_le.mp (hd j)
  have h : Holds (row m a w i) ((∑ j, N i j * d j) + u * ∑ j, N i j * a j.val) := by
    apply Holds.add
    · exact total_ok fun j => (hm i j).mul (hf j)
    · apply Holds.mul
      · simpa [Holds] using abs_le.mp hu
      · exact total_ok fun j => (hm i j).mul (fixed_ok _)
  exact lt_of_lt_of_le (by exact_mod_cast hr i (fun e => hi (Fin.ext e))) h.1

theorem weighted_error (hm : ∀ i j : I, Holds (m i j) (N i j))
    (hr : ∀ i : I, i.val ≠ 0 → 0 < (row m a w i).1)
    (hw : ∀ i : I, 0 < w i.val) (ha : a 0 = V)
    {v : Vect} (hv : N *ᵥ v = 0) (l : I) :
    |(V : ℝ) * v l - v 0 * a l.val| ≤ |v 0| * w l.val := by
  let e := fun j : I => (V : ℝ) * v j - v 0 * a j.val
  have e0 : e 0 = 0 := by simp [e, ha, mul_comm]
  have wp (j : I) : 0 < (w j.val : ℝ) := by exact_mod_cast hw j
  obtain ⟨i, _, hmax⟩ := exists_max_image univ (fun j : I => |e j| / (w j.val : ℝ))
    ⟨0, mem_univ _⟩
  apply (div_le_iff₀ (wp l)).mp
  apply (hmax l (mem_univ _)).trans
  by_contra! hbad
  have hv0 := (lt_div_iff (wp i)).mp hbad
  have hp := (mul_nonneg (abs_nonneg _) (wp i).le).trans_lt hv0
  have hn := abs_pos.mp hp
  have hi : i ≠ 0 := by intro he; subst i; exact hn e0
  let t := (w i.val : ℝ) / e i
  let d := fun j => t * e j
  have hd (j : I) : |d j| ≤ w j.val := by
    have h := (div_le_div_iff (wp j) (wp i)).mp (hmax j (mem_univ _))
    dsimp only [d,t]
    rw [abs_mul, abs_div, abs_of_pos (wp i), div_mul_eq_mul_div, div_le_iff₀ hp,
      mul_comm, mul_comm (w j.val : ℝ)]
    exact h
  have hu : |t * v 0| ≤ 1 := by
    dsimp only [t]
    rw [abs_mul, abs_div, abs_of_pos (wp i), div_mul_eq_mul_div, div_le_iff₀ hp,
      one_mul, mul_comm]
    exact hv0.le
  have hdi : d i = w i.val := div_mul_cancel₀ _ hn
  have hd0 : d 0 = 0 := by simp [d,e0]
  have h := face_positive hm hr i hi hd hd0 hdi hu
  have he : (∑ j, N i j * d j) + (t * v 0) * (∑ j, N i j * a j.val) =
      t * V * (N *ᵥ v) i := by
    change _ = _ * (∑ j, N i j * v j)
    rw [mul_sum, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [d,e]
    ring
  rw [he,hv,Pi.zero_apply,mul_zero] at h
  exact lt_irrefl _ h

theorem normalized (hm : ∀ i j : I, Holds (m i j) (N i j))
    (hr : ∀ i : I, i.val ≠ 0 → 0 < (row m a w i).1)
    (hw : ∀ i : I, 0 < w i.val) (ha : a 0 = V) (hdet : N.det = 0) :
    ∃ v : Vect, N *ᵥ v = 0 ∧ v 0 = 1 ∧ ∀ i : I, Holds (band a w i) ((V : ℝ) * v i) := by
  have hni : ¬ Function.Injective N.mulVec := by
    intro hin
    have hu : IsUnit N := Matrix.mulVec_injective_iff_isUnit.mp hin
    have hh : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).mp hu
    exact isUnit_iff_ne_zero.mp hh hdet
  unfold Function.Injective at hni
  push_neg at hni
  obtain ⟨x, y, hx, hne⟩ := hni
  let q := x - y
  have hq : N *ᵥ q = 0 := by rw [show q = x-y from rfl, Matrix.mulVec_sub, hx, sub_self]
  have h0 : q 0 ≠ 0 := by
    intro h
    apply hne
    apply sub_eq_zero.mp
    funext i
    have hi := weighted_error hm hr hw ha hq i
    rw [h, zero_mul, sub_zero, abs_zero, zero_mul, abs_nonpos_iff] at hi
    exact (mul_eq_zero.mp hi).resolve_left (by norm_num [V])
  let v := (q 0)⁻¹ • q
  have hv : N *ᵥ v = 0 := by simp [v, Matrix.mulVec_smul, hq]
  have hv0 : v 0 = 1 := inv_mul_cancel₀ h0
  refine ⟨v,hv,hv0,?_⟩
  intro i
  have he := weighted_error hm hr hw ha hv i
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

#print axioms weighted_error
#print axioms normalized
end Onset.Branch
