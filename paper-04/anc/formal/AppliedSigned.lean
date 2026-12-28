import Dominance
import Strict
import Below
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/- From strict diagonal dominance of the computed congruence to
   complex exclusion. Invertibility of the congruence factor is a conclusion. -/
namespace Gap.Applied
open Finset Matrix Dominance
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weight (d w : ι → ℝ) (A B : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => w i * ((if i = j then Gap.diag d B i else 0) - A i j)

def congruence (R V : Matrix ι ι ℝ) := Rᵀ * ((V + Vᵀ) * R)

omit [DecidableEq ι] in
lemma quadratic (Y : Matrix ι ι ℝ) (x : ι → ℝ) :
    form Y x = x ⬝ᵥ (Y *ᵥ x) := by
  unfold form Matrix.mulVec dotProduct
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma basic_value (d w : ι → ℝ) (A B : ι → ι → ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (weight d w A B *ᵥ x) = basic d w A B x := by
  unfold Matrix.mulVec dotProduct basic weight residual applyRow
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply,mul_assoc,← mul_sum,sub_mul,sum_sub_distrib,
    ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  ring

lemma form_congruence (d w : ι → ℝ) (A B : ι → ι → ℝ) (R : Matrix ι ι ℝ) (x : ι → ℝ) :
    form (congruence R (weight d w A B)) x = 2 * basic d w A B (R *ᵥ x) := by
  rw [quadratic,congruence,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    dotProduct_mulVec x,vecMul_transpose,Matrix.add_mulVec,dotProduct_add,
    ← basic_value,two_mul]
  congr 1
  rw [dotProduct_mulVec,vecMul_transpose,dotProduct_comm]

omit [DecidableEq ι] in
lemma congruence_symm (R V : Matrix ι ι ℝ) (i j : ι) :
    congruence R V i j = congruence R V j i := by
  have h : (congruence R V)ᵀ = congruence R V := by
    rw [congruence,transpose_mul,transpose_mul,transpose_transpose,transpose_add,
      transpose_transpose,add_comm,Matrix.mul_assoc]
  exact congrArg (fun Y : Matrix ι ι ℝ => Y j i) h

theorem signed_panel {d w x y : ι → ℝ} {A B : ι → ι → ℝ} (R : Matrix ι ι ℝ)
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j) (hw : ∀ i, 0 < w i)
    (hbal : ∀ j, (∑ i, w i * B i j) ≤ w j * Gap.diag d B j)
    (hmargin : ∀ i, 0 < margin (congruence R (weight d w A B)) i)
    (h : solves d A B x y) : x = 0 ∧ y = 0 := by
  have pos := positive (congruence_symm R (weight d w A B)) hmargin
  have hinj : Function.Injective R.mulVec := by
    intro u v he
    by_contra hn
    have ht := pos (u-v) (sub_ne_zero.mpr hn)
    rw [form_congruence, Matrix.mulVec_sub,he,sub_self] at ht
    simp [basic] at ht
  have hsur := Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  let g := fun i => |x i| + |y i| + 1
  have hg (i : ι) : 0 < g i := by dsimp only [g]; positivity
  have hgap (i : ι) : (x i)^2 + (y i)^2 ≤ (g i)^2 := by
    dsimp only [g]
    nlinarith [sq_abs (x i),sq_abs (y i),abs_nonneg (x i),abs_nonneg (y i),
      mul_nonneg (abs_nonneg (x i)) (abs_nonneg (y i))]
  have hpos (v : ι → ℝ) : 0 ≤ energy d w g A B v := by
    apply le_trans _ (energy_lower hd hB hw g v)
    obtain ⟨u,rfl⟩ := hsur v
    by_cases hu : u = 0
    · simp [hu,basic]
    have ht := pos u hu
    rw [form_congruence] at ht
    exact le_of_lt (pos_of_mul_pos_right ht (by norm_num))
  exact semidefinite_exclusion hd hB hw hg hbal hpos
    (fun i => (scale_facts x y i).1) (fun i => (scale_facts x y i).2.1)
    (fun i => by rw [add_assoc]; exact (scale_facts x y i).2.2) hgap h.1 h.2

#print axioms form_congruence
#print axioms signed_panel
end
end Gap.Applied