import Cofactor
import Mathlib.Data.Real.Sqrt

/- Existence by a one-dimensional intermediate value argument. The
   assumptions concern only the tail equations with y_k prescribed. -/
namespace Gap
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι]

def tauR (y : ι → ℝ) (i : ι) := 1 / Real.sqrt (1 + (y i)^2)
def force (d : ι → ℝ) (A B : ι → ι → ℝ) (y : ι → ℝ) (i : ι) :=
  (d i + applyRow B (tauR y) i) * y i - applyRow A (fun j => tauR y j * y j) i

namespace Tail
variable {d p V r z : ι → ℝ} {A B : ι → ι → ℝ} {k : ι}
    {Y : ℝ → ι → ℝ} {α : ℝ}

omit [Fintype ι] in
lemma unit (y : ι → ℝ) (i : ι) :
    0 < tauR y i ∧ tauR y i ≤ 1 ∧ |tauR y i * y i| ≤ 1 := by
  let n := Real.sqrt (1 + (y i)^2)
  have hn : 0 < n := by dsimp only [n]; positivity
  have hn1 : 1 ≤ n := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg (y i)) : (1:ℝ) ≤ 1 + (y i)^2)
  have hny : |y i| ≤ n := by
    simpa only [Real.sqrt_sq_eq_abs] using
      Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one : (y i)^2 ≤ 1 + (y i)^2)
  refine ⟨div_pos zero_lt_one hn, (div_le_one hn).mpr hn1,?_⟩
  rw [abs_mul, abs_of_pos (show 0 < tauR y i from div_pos zero_lt_one hn)]
  change 1 / n * _ ≤ _
  rw [div_mul_eq_mul_div,one_mul,div_le_one hn]
  exact hny

lemma force_pos (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (y : ι → ℝ) (h : (∑ j, |A k j|) / d k < y k) : 0 < force d A B y k := by
  have hsum : 0 ≤ ∑ j, |A k j| := sum_nonneg fun _ _ => abs_nonneg _
  have hy := (div_nonneg hsum (hd k).le).trans h.le
  have hb : 0 ≤ applyRow B (tauR y) k :=
    sum_nonneg fun j _ => mul_nonneg (hB k j) (unit y j).1.le
  apply sub_pos.mpr
  calc
    _ ≤ |applyRow A (fun j => tauR y j * y j) k| := le_abs_self _
    _ ≤ ∑ j, |A k j * (tauR y j * y j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A k j| := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (unit y j).2.2
    _ < y k * d k := (div_lt_iff (hd k)).mp h
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) hy

lemma line_control (hB : ∀ i j, 0 ≤ B i j) (hr : ∀ i, 0 < r i) (hrk : r k = 1)
    (hrow : ∀ i, i ≠ k → (∑ j, |A i j| * r j) < (d i + applyRow B V i) * r i)
    (y : ι → ℝ) (hV : ∀ i, V i ≤ tauR y i)
    (htail : ∀ i, i ≠ k → force d A B y i = 0)
    (i : ι) : |y i| ≤ r i * |y k| := by
  apply Pivot.maximum (D := fun j => d j + applyRow B V j) (K := fun i j => |A i j|)
    (fun _ _ => abs_nonneg _) hr hrk hrow _ i
  intro j hj
  have hm : d j + applyRow B V j ≤ d j + applyRow B (tauR y) j :=
    add_le_add le_rfl (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hV l) (hB j l))
  have he := sub_eq_zero.mp (htail j hj)
  calc
    _ ≤ |d j + applyRow B (tauR y) j| * |y j| :=
      mul_le_mul_of_nonneg_right (hm.trans (le_abs_self _)) (abs_nonneg _)
    _ = |applyRow A (fun l => tauR y l * y l) j| := by rw [← abs_mul,he]
    _ ≤ ∑ l, |A j l * (tauR y l * y l)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := sum_le_sum fun l _ => by
      rw [abs_mul, abs_mul, abs_of_pos (unit y l).1]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (unit y l).2.1)
        (abs_nonneg _)

variable [DecidableEq ι]

def upper (d r z : ι → ℝ) (B : ι → ι → ℝ) (k : ι) (α : ℝ) (y : ι → ℝ) :=
  α * tauR y k + ∑ i, |z i * drift d (tauR y) B i| * r i

lemma paired (hz : ∀ j, diag d B j * z j - ∑ i, z i * A i j = if j = k then α else 0)
    (y : ι → ℝ) (htail : ∀ i, i ≠ k → force d A B y i = 0) :
    z k * force d A B y k = α * (tauR y k * y k) +
      ∑ i, z i * drift d (tauR y) B i * y i := by
  rw [← Pivot.pairing hz (fun i => tauR y i * y i),← sum_add_distrib]
  symm
  calc
    _ = ∑ i, z i * force d A B y i := by
      apply sum_congr rfl
      intro i _
      rw [drift_eq, residual, force]
      ring
    _ = _ := by
      apply sum_eq_single k
      · intro i _ hi
        rw [htail i hi,mul_zero]
      · intro h
        exact (h (mem_univ k)).elim

lemma upper_bound (hz : ∀ j, diag d B j * z j - ∑ i, z i * A i j = if j = k then α else 0)
    (y : ι → ℝ) (htail : ∀ i, i ≠ k → force d A B y i = 0)
    (hyk : 0 < y k) (hbound : ∀ i, |y i| ≤ r i * |y k|) :
    z k * force d A B y k ≤ upper d r z B k α y * y k := by
  rw [paired hz y htail,upper,add_mul,sum_mul,← mul_assoc]
  refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
  calc
    _ ≤ |z i * drift d (tauR y) B i * y i| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul,mul_assoc |z i * _|]
      exact mul_le_mul_of_nonneg_left (by simpa only [abs_of_pos hyk] using hbound i)
        (abs_nonneg _)

omit [DecidableEq ι] [Fintype ι] in
lemma tau_cont (hY : Continuous Y) (i : ι) : Continuous fun x => tauR (Y x) i := by
  have hi := (continuous_apply i).comp hY
  exact continuous_const.div (continuous_const.add (hi.pow 2)).sqrt
    (fun x => (Real.sqrt_pos.2 (by positivity)).ne')

omit [DecidableEq ι] in
lemma force_cont (d : ι → ℝ) (A B : ι → ι → ℝ) (k : ι) (hY : Continuous Y) :
    Continuous fun x => force d A B (Y x) k := by
  unfold force applyRow
  apply Continuous.sub
  · refine (continuous_const.add (continuous_finset_sum _ fun j _ =>
      continuous_const.mul (tau_cont hY j))).mul ?_
    exact (continuous_apply k).comp hY
  · exact continuous_finset_sum _ fun j _ =>
      continuous_const.mul ((tau_cont hY j).mul ((continuous_apply j).comp hY))

omit [DecidableEq ι] in
lemma upper_cont (d r z : ι → ℝ) (B : ι → ι → ℝ) (k : ι) (α : ℝ) (hY : Continuous Y) :
    Continuous fun x => upper d r z B k α (Y x) := by
  unfold upper
  refine (continuous_const.mul (tau_cont hY k)).add (continuous_finset_sum _ fun i _ => ?_)
  simp_rw [drift_eq, applyRow]
  apply Continuous.mul _ continuous_const
  apply Continuous.abs
  apply Continuous.mul continuous_const
  exact (continuous_const.add (continuous_finset_sum _ fun j _ =>
    continuous_const.mul (tau_cont hY j))).sub (continuous_const.mul (tau_cont hY i))

/-- Negative determinant forces a second root, using a continuous curve
    of solutions of the tail equations. -/
theorem root
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (hp : ∀ i, 0 < p i) (hpk : p k = 1)
    (hcol : ∀ j, j ≠ k → (∑ i, |A i j| * p i) < diag d B j * p j)
    (hr : ∀ i, 0 < r i) (hrk : r k = 1)
    (hrow : ∀ i, i ≠ k → (∑ j, |A i j| * r j) < (d i + applyRow B V i) * r i)
    (hdet : (linearization (diag d B) A).det < 0)
    (hY : Continuous Y) (hk : ∀ x, Y x k = x) (hzero : Y 0 = 0)
    (hV : ∀ x i, V i ≤ tauR (Y x) i)
    (htail : ∀ x i, i ≠ k → force d A B (Y x) i = 0) :
    ∃ y : ι → ℝ, 0 < y k ∧ ∀ i, force d A B y i = 0 := by
  let M := linearization (diag d B) A
  let z := M.adjugate k
  have hzk : 0 < z k := Cofactor.positive (diag_pos hd hB) hp hpk hcol
  have hz (j : ι) : diag d B j * z j - ∑ i, z i * A i j =
      if j = k then M.det else 0 := by
    have h : (M.adjugate * M) k j = (M.det • (1 : Matrix ι ι ℝ)) k j := by
      rw [Matrix.adjugate_mul]
    rw [Matrix.mul_apply] at h
    have eqM (i : ι) : M i j = (if i = j then diag d B i else 0) - A i j := by
      simp [M,linearization,Matrix.diagonal_apply]
    simp only [eqM, mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_eq',
      mem_univ, if_true, Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] at h
    rw [mul_comm (diag d B j)]
    refine h.trans ?_
    by_cases e : j = k
    · simp [e]
    · simp [e,Ne.symm e]
  have hneg : upper d r z B k M.det (Y 0) < 0 := by
    rw [hzero]
    simpa [upper,drift,tauR] using (show M.det < 0 from hdet)
  have hopen := isOpen_lt (upper_cont d r z B k M.det hY) (continuous_const (y := (0:ℝ)))
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen (0 : ℝ) hneg
  let a := ε/2
  have ha : 0 < a := by dsimp only [a]; linarith
  have hU : upper d r z B k M.det (Y a) < 0 :=
    hball (show a ∈ Metric.ball (0:ℝ) ε by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ha];dsimp only [a];linarith)
  have hy : 0 < Y a k := by rw [hk];exact ha
  have hlo : force d A B (Y a) k < 0 := by
    have hc := line_control hB hr hrk hrow (Y a) (hV a) (htail a)
    have hh := (upper_bound hz (Y a) (htail a) hy hc).trans_lt
      (mul_neg_of_neg_of_pos hU hy)
    exact neg_of_mul_neg_right hh hzk.le
  let b := max a ((∑ j, |A k j|) / d k) + 1
  have hb : (∑ j, |A k j|) / d k < Y b k := by
    rw [hk]
    exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hhi := force_pos hd hB (Y b) hb
  have hab : a ≤ b := le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
  obtain ⟨x,hx,hf⟩ := intermediate_value_Icc hab (force_cont d A B k hY).continuousOn
    (show (0:ℝ) ∈ Set.Icc (force d A B (Y a) k) (force d A B (Y b) k) from ⟨hlo.le,hhi.le⟩)
  refine ⟨Y x, by rw [hk]; exact ha.trans_le hx.1,?_⟩
  intro i
  by_cases hi : i = k
  · subst i
    exact hf
  exact htail x i hi

end Tail
#print axioms Tail.line_control
#print axioms Tail.upper_bound
#print axioms Tail.root
end
end Gap
