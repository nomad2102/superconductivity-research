import DegreeIntegral
import Eight
import Mathlib.Analysis.SpecialFunctions.Sqrt

/- Opposite sign for an arbitrary finite directed gap system. -/
namespace Gap.Degree
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma smooth_tau (i : ι) : ContDiff ℝ ⊤ (fun x : ι → ℝ => tauR x i) := by
  unfold tauR
  refine contDiff_const.div ((contDiff_const.add ((contDiff_apply ℝ ℝ i).pow 2)).sqrt ?_) ?_
  · intro x
    positivity
  · intro x
    positivity

def mass (d : ι → ℝ) (B : ι → ι → ℝ) (i : ι) (x : ι → ℝ) :=
  d i + applyRow B (tauR x) i

def pairing (A : ι → ι → ℝ) (i : ι) (x : ι → ℝ) :=
  applyRow A (fun j => tauR x j * x j) i

def system (d : ι → ℝ) (A B : ι → ι → ℝ) (i : ι) (x : ι → ℝ) :=
  force d A B x i

variable (d : ι → ℝ) (A B : ι → ι → ℝ)

omit [DecidableEq ι] in
lemma smooth_mass (i : ι) : ContDiff ℝ ⊤ (mass d B i) := by
  unfold mass applyRow
  exact contDiff_const.add <| ContDiff.sum fun j _ => contDiff_const.mul (smooth_tau j)

omit [DecidableEq ι] in
lemma smooth_pairing (i : ι) : ContDiff ℝ ⊤ (pairing A i) := by
  unfold pairing applyRow
  exact ContDiff.sum fun j _ =>
    contDiff_const.mul ((smooth_tau j).mul (contDiff_apply ℝ ℝ j))

omit [DecidableEq ι] in
lemma smooth_system (i : ι) : ContDiff ℝ ⊤ (system d A B i) :=
  ((smooth_mass d B i).mul (contDiff_apply ℝ ℝ i)).sub (smooth_pairing A i)

lemma linear_term {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ⊤ f) (i j : ι) :
    pd (fun x => f x * x i) j 0 = if i = j then f 0 else 0 := by
  have hi := hasFDerivAt_apply (𝕜 := ℝ) i (0 : ι → ℝ)
  unfold pd
  rw [fderiv_mul (hf.differentiable le_top 0) hi.differentiableAt,hi.fderiv]
  simp [Pi.single_apply,mul_ite]

lemma pairing_deriv (i j : ι) : pd (pairing A i) j 0 = A i j := by
  let g (k : ι) (x : ι → ℝ) := tauR x k * x k
  have hg (k : ι) : ContDiff ℝ ⊤ (g k) := (smooth_tau k).mul (contDiff_apply ℝ ℝ k)
  change fderiv ℝ (fun x => ∑ k, A i k * g k x) 0 (Pi.single j 1) = _
  rw [fderiv_sum (A := fun k x => A i k * g k x)
      (fun k _ => ((hg k).differentiable le_top 0).const_mul _),
    ContinuousLinearMap.sum_apply]
  have he (k : ι) :
      fderiv ℝ (fun x => A i k * g k x) 0 (Pi.single j 1) =
        if k = j then A i k else 0 := by
    rw [fderiv_const_mul ((hg k).differentiable le_top 0),ContinuousLinearMap.smul_apply]
    change A i k * pd (fun x => tauR x k * x k) j 0 = _
    rw [linear_term (smooth_tau k)]
    simp [tauR,mul_ite]
  simp only [he,sum_ite_eq',mem_univ,if_true]

/-- The unscaled force has exactly the linearization in the gap equation. -/
theorem system_jac : jac (system d A B) 0 = linearization (diag d B) A := by
  ext i j
  change fderiv ℝ (fun x => mass d B i x * x i - pairing A i x) 0 (Pi.single j 1) = _
  rw [fderiv_sub (((smooth_mass d B i).mul (contDiff_apply ℝ ℝ i)).differentiable le_top 0)
    ((smooth_pairing A i).differentiable le_top 0), ContinuousLinearMap.sub_apply]
  change pd (fun x => mass d B i x * x i) j 0 - pd (pairing A i) j 0 = _
  rw [linear_term (smooth_mass d B i), pairing_deriv]
  simp [mass,applyRow,tauR,linearization,Matrix.diagonal_apply,Gap.diag]

variable {d A B}

omit [DecidableEq ι] in
lemma outward_system (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j) :
    ∃ R : ℝ, 1 ≤ R ∧ Outward (system d A B) R := by
  let S (i : ι) := ∑ j, |A i j|
  let r (i : ι) := (1 + S i) / d i
  have hs (i : ι) : 0 ≤ S i := sum_nonneg fun _ _ => abs_nonneg _
  have hr (i : ι) : 0 ≤ r i :=
    div_nonneg (add_nonneg zero_le_one (hs i)) (hd i).le
  let R := 1 + ∑ i, r i
  have hR : 1 ≤ R := le_add_of_nonneg_right (sum_nonneg fun i _ => hr i)
  refine ⟨R,hR,?_⟩
  intro i x
  have hi : r i ≤ R := (single_le_sum (f := r) (fun j _ => hr j) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)
  have hm : d i ≤ mass d B i x := le_add_of_nonneg_right (sum_nonneg fun j _ =>
    mul_nonneg (hB i j) (Tail.unit x j).1.le)
  have hp : |pairing A i x| ≤ S i := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Tail.unit x j).2.2
  have hh (a : ℝ) (ha : R < a) : 1 + S i ≤ mass d B i x * a := by
    calc
      _ ≤ a * d i := (div_le_iff₀ (hd i)).mp (hi.trans ha.le)
      _ ≤ _ := by
        rw [mul_comm a]
        exact mul_le_mul_of_nonneg_right hm ((hr i).trans (hi.trans ha.le))
  change (R < x i → 1 ≤ mass d B i x * x i - pairing A i x) ∧
    (x i < -R → mass d B i x * x i - pairing A i x ≤ -1)
  constructor
  · intro hx
    linarith only [hh _ hx,(abs_le.mp hp).2]
  · intro hx
    linarith only [hh (-x i) (by linarith),(abs_le.mp hp).1]

/-- Negative determinant forces a pair of nonzero real solutions. -/
theorem opposite_sign (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (hdet : (linearization (diag d B) A).det < 0) :
    ∃ y : ι → ℝ, y ≠ 0 ∧ solves d A B y 0 ∧ solves d A B (-y) 0 := by
  obtain ⟨R,hR,ho⟩ := outward_system (A := A) hd hB
  obtain ⟨y,hy,hj⟩ := outward_zero (smooth_system d A B) ho hR
  refine ⟨y,?_,real_solves hy,real_solves (opposite hy)⟩
  intro he
  rw [he,system_jac] at hj
  exact hdet.not_le hj

#print axioms system_jac
#print axioms outward_system
#print axioms opposite_sign
end
end Gap.Degree
