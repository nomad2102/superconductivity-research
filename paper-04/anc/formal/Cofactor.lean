import Pivot
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/- A positive diagonal cofactor constructs the left certificate even when
   the original matrix is singular. No hypothesis on the inverse of M. -/
namespace Gap
open Finset Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {D p : ι → ℝ} {A : ι → ι → ℝ} {k : ι}

def linearization (D : ι → ℝ) (A : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal D - Matrix.of A

namespace Cofactor

def path (D : ι → ℝ) (A : ι → ι → ℝ) (k : ι) (s : ℝ) : Matrix ι ι ℝ :=
  (Matrix.diagonal D - s • Matrix.of A).updateColumn k (Pi.single k 1)

lemma left_action (D v : ι → ℝ) (A : ι → ι → ℝ) (k j : ι) (s : ℝ) :
    (v ᵥ* path D A k s) j =
    if j = k then v k else D j * v j - s * ∑ i, v i * A i j := by
  by_cases e : j = k
  · subst j
    simp [Matrix.vecMul,dotProduct,path,Pi.single_apply]
  · rw [if_neg e]
    change (∑ i, v i * (path D A k s i j)) = _
    simp only [path, Matrix.updateColumn_ne e, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, of_apply, diagonal_apply, mul_sub, sum_sub_distrib, mul_ite,
      mul_zero, sum_ite_eq', mem_univ, if_true]
    rw [mul_comm (D j), mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma nonsingular (hD : ∀ i, 0 < D i) (hp : ∀ i, 0 < p i) (hpk : p k = 1)
    (hcol : ∀ j, j ≠ k → (∑ i, |A i j| * p i) < D j * p j)
    (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : (path D A k s).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro a b he
  change a ᵥ* path D A k s = b ᵥ* path D A k s at he
  let v := a-b
  have hz : v ᵥ* path D A k s = 0 := by
    dsimp only [v]
    rw [Matrix.sub_vecMul, he, sub_self]
  have hv (j : ι) : (if j = k then v k else D j * v j - s * ∑ i, v i * A i j) = 0 := by
    rw [← left_action, hz]; rfl
  have hk : v k = 0 := by simpa using hv k
  have hcomp (j : ι) (hj : j ≠ k) : D j * |v j| ≤ ∑ i, |A i j| * |v i| := by
    have heq := hv j
    rw [if_neg hj, sub_eq_zero] at heq
    calc
      _ = |D j * v j| := by rw [abs_mul, abs_of_pos (hD j)]
      _ = s * |∑ i, v i * A i j| := by rw [heq,abs_mul,abs_of_nonneg hs.1]
      _ ≤ |∑ i, v i * A i j| := mul_le_of_le_one_left (abs_nonneg _) hs.2
      _ ≤ ∑ i, |v i * A i j| := abs_sum_le_sum_abs _ _
      _ = _ := sum_congr rfl (fun i _ => by rw [abs_mul, mul_comm])
  apply sub_eq_zero.mp
  funext i
  have hbound := Pivot.maximum (K := fun j l => |A l j|) (fun _ _ => abs_nonneg _)
    hp hpk hcol hcomp i
  rw [hk,abs_zero,mul_zero,abs_nonpos_iff] at hbound
  exact hbound

lemma positive (hD : ∀ i, 0 < D i) (hp : ∀ i, 0 < p i) (hpk : p k = 1)
    (hcol : ∀ j, j ≠ k → (∑ i, |A i j| * p i) < D j * p j) :
    0 < (linearization D A).adjugate k k := by
  have hf : Continuous fun s : ℝ => (path D A k s).det := by
    apply Continuous.matrix_det
    exact (continuous_const.sub (continuous_id.smul continuous_const)).matrix_updateColumn k
      continuous_const
  have h0 : 0 < (path D A k 0).det := by
    have he : path D A k 0 = diagonal (fun i => if i = k then 1 else D i) := by
      ext i j
      by_cases hij : i = j
      · subst i
        by_cases hj : j = k <;> simp [path,updateColumn_apply,diagonal_apply,Pi.single_apply,hj]
      · by_cases hj : j = k
        · subst j
          simp [path,diagonal_apply,Pi.single_apply,hij]
        · simp [path,updateColumn_ne hj,diagonal_apply,hij]
    rw [he,det_diagonal]
    apply prod_pos
    intro i _
    split
    · exact zero_lt_one
    · exact hD i
  have h1 : 0 < (path D A k 1).det := by
    by_contra! h
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
      hf.continuousOn (show (0 : ℝ) ∈ Set.Icc (path D A k 1).det (path D A k 0).det from
        ⟨h,h0.le⟩)
    exact nonsingular hD hp hpk hcol s hs he
  let M := linearization D A
  have he : M.adjugate k k = (path D A k 1).det := by
    change M.adjugateᵀ k k = _
    rw [adjugate_transpose,adjugate_apply,updateRow_transpose,det_transpose]
    simp [path,M,linearization]
  change 0 < M.adjugate k k
  rw [he]
  exact h1

theorem certificate (hD : ∀ i, 0 < D i) (hp : ∀ i, 0 < p i) (hpk : p k = 1)
    (hcol : ∀ j, j ≠ k → (∑ i, |A i j| * p i) < D j * p j)
    (hdet : 0 ≤ (linearization D A).det) :
    ∃ (z : ι → ℝ) (α : ℝ), z k = 1 ∧ 0 ≤ α ∧
      ∀ j, D j * z j - ∑ i, z i * A i j = if j = k then α else 0 := by
  let M := linearization D A
  let c := M.adjugate k k
  have hc : 0 < c := positive hD hp hpk hcol
  refine ⟨fun i => M.adjugate k i / c, M.det / c, div_self hc.ne',div_nonneg hdet hc.le,?_⟩
  intro j
  have h : (M.adjugate * M) k j = (M.det • (1 : Matrix ι ι ℝ)) k j := by
    rw [Matrix.adjugate_mul]
  rw [Matrix.mul_apply] at h
  simp only [show ∀ i, M i j = (if i = j then D i else 0) - A i j from
    fun i => by simp [M,linearization,diagonal_apply], mul_sub, mul_ite, mul_zero,
    sum_sub_distrib, sum_ite_eq',mem_univ,if_true,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul] at h
  simp only [div_mul_eq_mul_div,← sum_div,← mul_div_assoc,← sub_div]
  rw [mul_comm (D j),h]
  by_cases hj : j = k
  · simp [hj]
  · simp [hj,Ne.symm hj]

end Cofactor

variable {d r z ℓ x y m t : ι → ℝ} {B : ι → ι → ℝ} {g γ : ℝ}

/-- Theorem 3 with the determinant hypothesis, including equality. -/
theorem single_coordinate
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i) (hpk : p k = 1) (hrk : r k = 1)
    (hcol : ∀ j, j ≠ k → (∑ i, |A i j| * p i) < Gap.diag d B j * p j)
    (hrow : ∀ i, i ≠ k → (∑ j, |A i j| * r j) < (d i + applyRow B ℓ i) * r i)
    (hγ : 1 + g^2 ≤ γ)
    (hcost : 0 < Gap.diag d B k - pivotCost p r B k -
      γ * ∑ j ∈ univ.erase k, (p j * Gap.diag d B j * r j + pivotCost p r B j) * (r j)^2)
    (hdet : 0 ≤ (linearization (Gap.diag d B) A).det)
    (hg : m k ≤ g) (hℓ : ∀ i, ℓ i ≤ t i)
    (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1)
    (hm : ∀ i, 0 ≤ m i) (hm2 : ∀ i, (m i)^2 = (x i)^2 + (y i)^2)
    (hunit : ∀ i, (t i)^2 * (1 + (m i)^2) = 1)
    (hx : ∀ i, (d i + applyRow B t i) * x i = applyRow A (fun j => t j * x j) i)
    (hy : ∀ i, (d i + applyRow B t i) * y i = applyRow A (fun j => t j * y j) i) :
    x = 0 ∧ y = 0 := by
  obtain ⟨v,α,hv,ha,he⟩ := Cofactor.certificate (diag_pos hd hB) hp hpk hcol hdet
  exact pivot_exclusion hd hB hp hr hpk hrk hcol hrow hγ hcost hv ha he
    hg hℓ ht ht1 hm hm2 hunit hx hy

#print axioms Cofactor.nonsingular
#print axioms Cofactor.positive
#print axioms Cofactor.certificate
#print axioms single_coordinate
end
end Gap
