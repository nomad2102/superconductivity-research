import PivotSpinBase

/- A real parameter fixes one spin. The remaining spins are scaled by
   their row weights so that the ordinary supremum metric is suitable. -/
namespace Gap
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Spin
structure Problem (ι : Type*) [Fintype ι] [DecidableEq ι] where
  d : ι → ℝ
  V : ι → ℝ
  r : ι → ℝ
  A : ι → ι → ℝ
  B : ι → ι → ℝ
  k : ι
  hd : ∀ i, 0 < d i
  hB : ∀ i j, 0 ≤ B i j
  hr : ∀ i, 0 < r i
  hv : ∀ i, 0 ≤ V i
  hvk : V k = 0
  hv2 : ∀ i, i ≠ k → (V i)^2 * ((d i)^2 + (∑ j, |A i j|)^2) ≤ (d i)^2
  hcon : ∀ i, i ≠ k → (∑ j, if j = k then (0 : ℝ) else max |A i j| (B i j) * r j) ≤
      9/10 * (d i + applyRow B V i) * r i

namespace Problem
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Problem ι)

def t (x : ℝ) (z : ι → ℂ) (j : ι) : ℝ :=
  if j = P.k then tau x else clip (P.V j) (P.r j * (z j).re)

def u (x : ℝ) (z : ι → ℂ) (j : ι) : ℝ :=
  if j = P.k then tau x * x else clip (-1) (P.r j * (z j).im)

def mass (x : ℝ) (z : ι → ℂ) (i : ι) : ℝ := P.d i + applyRow P.B (P.t x z) i
def field (x : ℝ) (z : ι → ℂ) (i : ι) : ℝ := applyRow P.A (P.u x z) i

def gap (x : ℝ) (z : ι → ℂ) (i : ι) : ℝ :=
  if i = P.k then x else P.field x z i / P.mass x z i

def step (x : ℝ) (z : ι → ℂ) (i : ι) : ℂ := (P.r i)⁻¹ • spin (P.gap x z i)

lemma lower (i : ι) : P.d i ≤ P.d i + applyRow P.B P.V i :=
  le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (P.hB i j) (P.hv j))

lemma mass_lower (x : ℝ) (z : ι → ℂ) (i : ι) :
    P.d i + applyRow P.B P.V i ≤ P.mass x z i := by
  apply add_le_add le_rfl
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (P.hB i j)
  by_cases hj : j = P.k
  · rw [hj, P.hvk, t, if_pos rfl]
    exact (tau_pos _).le
  · rw [t, if_neg hj]
    exact le_max_left _ _

lemma mass_pos (x : ℝ) (z : ι → ℂ) (i : ι) : 0 < P.mass x z i :=
  ((P.hd i).trans_le (P.lower i)).trans_le (P.mass_lower x z i)

lemma field_bound (x : ℝ) (z : ι → ℂ) (i : ι) : |P.field x z i| ≤ ∑ j, |P.A i j| := by
  unfold field applyRow
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  unfold u
  split
  · exact im_le _
  · exact clip_abs _

lemma row_dist (x : ℝ) (z w : ι → ℂ) (i : ι) (hi : i ≠ P.k) :
    dist (⟨P.mass x z i, P.field x z i⟩ : ℂ) ⟨P.mass x w i, P.field x w i⟩ ≤
      9/10 * (P.d i + applyRow P.B P.V i) * P.r i * dist z w := by
  let e := fun j => (⟨P.B i j * (P.t x z j - P.t x w j),
                      P.A i j * (P.u x z j - P.u x w j)⟩ : ℂ)
  have hsum : (⟨P.mass x z i, P.field x z i⟩ : ℂ) - ⟨P.mass x w i, P.field x w i⟩ =
      ∑ j, e j := by
    apply Complex.ext <;> simp [e, mass, field, applyRow, mul_sub, sum_sub_distrib]
  rw [dist_eq_norm, hsum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (P.hcon i hi) dist_nonneg))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  by_cases hj : j = P.k
  · have he : e j = 0 := by
      apply Complex.ext <;> simp [e, t, u, hj]
    rw [he, norm_zero, if_pos hj, zero_mul]
  rw [if_neg hj]
  dsimp only [e, t, u]
  simp only [if_neg hj]
  exact (entry_dist (l := P.V j) (A := P.A i j) (P.hB i j) (P.hr j) (z j) (w j)).trans
    (mul_le_mul_of_nonneg_left (dist_le_pi_dist z w j)
      (mul_nonneg ((P.hB i j).trans (le_max_right _ _)) (P.hr j).le))

lemma contract (x : ℝ) (z w : ι → ℂ) :
    dist (P.step x z) (P.step x w) ≤ 9/10 * dist z w := by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  by_cases hi : i = P.k
  · simp only [step, gap, if_pos hi, dist_self]
    positivity
  have hl := (P.hd i).trans_le (P.lower i)
  have h := (normalize_dist (b := P.field x z i) (d := P.field x w i) hl
    (P.mass_lower x z i) (P.mass_lower x w i)).trans (P.row_dist x z w i hi)
  simp only [step, gap, if_neg hi, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (P.hr i))]
  rw [inv_mul_le_iff₀ (P.hr i)]
  apply (mul_le_mul_iff_of_pos_left hl).mp
  refine h.trans_eq ?_
  ring

lemma gap_cont {z : ℝ → ι → ℂ} (hz : Continuous z) :
    Continuous (fun x => P.gap x (z x)) := by
  apply continuous_pi
  intro i
  by_cases hi : i = P.k
  · simp only [gap, if_pos hi]
    exact continuous_id
  have ht (j : ι) : Continuous (fun x => P.t x (z x) j) := by
    by_cases hj : j = P.k
    · simp only [t, if_pos hj]
      exact tau_cont
    · simp only [t, if_neg hj, clip]
      exact continuous_const.max (continuous_const.min
        (continuous_const.mul (Complex.continuous_re.comp ((continuous_apply j).comp hz))))
  have hu (j : ι) : Continuous (fun x => P.u x (z x) j) := by
    by_cases hj : j = P.k
    · simp only [u, if_pos hj]
      exact tau_cont.mul continuous_id
    · simp only [u, if_neg hj, clip]
      exact continuous_const.max (continuous_const.min
        (continuous_const.mul (Complex.continuous_im.comp ((continuous_apply j).comp hz))))
  have hmass : Continuous (fun x => P.mass x (z x) i) :=
    continuous_const.add (continuous_finset_sum _ fun j _ => continuous_const.mul (ht j))
  have hfield : Continuous (fun x => P.field x (z x) i) :=
    continuous_finset_sum _ fun j _ => continuous_const.mul (hu j)
  simp only [gap, if_neg hi]
  exact hfield.div hmass fun x => (P.mass_pos x (z x) i).ne'

lemma step_cont (z : ι → ℂ) : Continuous (fun x => P.step x z) := by
  apply continuous_pi
  intro i
  have hgap := P.gap_cont (z := fun _ => z) continuous_const
  exact continuous_const.smul (spin_cont.comp ((continuous_apply i).comp hgap))

/-- The row budget makes the clamp on the real component inactive at a
    fixed point, since even one update always lands in the allowed box. -/
lemma lower_tau (x : ℝ) (z : ι → ℂ) (i : ι) : P.V i ≤ tau (P.gap x z i) := by
  by_cases hi : i = P.k
  · rw [hi, P.hvk]
    exact (tau_pos _).le
  let y := P.gap x z i
  have hm := (P.lower i).trans (P.mass_lower x z i)
  have hg : P.d i * |y| ≤ ∑ j, |P.A i j| := by
    refine (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans (le_trans ?_ (P.field_bound x z i))
    dsimp only [y, gap]
    rw [if_neg hi, abs_div, abs_of_pos (P.mass_pos x z i), mul_div_cancel₀ _ (P.mass_pos x z i).ne']
  have hs := pow_le_pow_left (mul_nonneg (P.hd i).le (abs_nonneg _)) hg 2
  rw [mul_pow, sq_abs] at hs
  have hv : P.V i ^ 2 * (1 + y^2) ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_left (pow_pos (P.hd i) 2)).mp
    calc
      _ = P.V i ^ 2 * (P.d i ^ 2 + P.d i ^ 2 * y^2) := by ring
      _ ≤ P.V i ^ 2 * (P.d i ^ 2 + (∑ j, |P.A i j|)^2) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hs) (sq_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact P.hv2 i hi
  have ht : P.V i ^ 2 ≤ (tau y)^2 := by
    apply (mul_le_mul_iff_of_pos_right (show 0 < 1+y^2 by positivity)).mp
    rw [tau_unit]
    exact hv
  change P.V i ≤ tau y
  nlinarith only [ht, tau_pos y]

lemma recover {x : ℝ} {z : ι → ℂ} (hf : P.step x z = z) :
    P.t x z = (fun j => tau (P.gap x z j)) ∧
    P.u x z = (fun j => tau (P.gap x z j) * P.gap x z j) := by
  have he (j : ι) : P.r j • z j = spin (P.gap x z j) := by
    calc
      _ = P.r j • P.step x z j := by rw [hf]
      _ = _ := by rw [step, smul_smul, mul_inv_cancel₀ (P.hr j).ne', one_smul]
  constructor
  · funext j
    by_cases hj : j = P.k
    · simp only [t, gap, if_pos hj]
    · have h : P.r j * (z j).re = tau (P.gap x z j) := by
        simpa only [Complex.smul_re, smul_eq_mul, spin] using congrArg Complex.re (he j)
      rw [t, if_neg hj, h]
      exact clip_id (P.lower_tau x z j) (tau_le _)
  · funext j
    by_cases hj : j = P.k
    · simp only [u, gap, if_pos hj]
    · have h : P.r j * (z j).im = tau (P.gap x z j) * P.gap x z j := by
        simpa only [Complex.smul_im, smul_eq_mul, spin] using congrArg Complex.im (he j)
      rw [u, if_neg hj, h]
      exact clip_id (abs_le.mp (im_le _)).1 (abs_le.mp (im_le _)).2

lemma at_zero : ∃ z, P.step 0 z = z ∧ P.gap 0 z = 0 := by
  let z := fun i => (P.r i)⁻¹ • spin 0
  have hu : P.u 0 z = 0 := by
    funext j
    simp [u, z, spin, clip, min_eq_right zero_le_one, max_eq_right (neg_nonpos.mpr zero_le_one)]
  have hy : P.gap 0 z = 0 := by
    funext i
    simp [gap, field, hu, applyRow]
  refine ⟨z, ?_, hy⟩
  funext i
  change (P.r i)⁻¹ • spin (P.gap 0 z i) = (P.r i)⁻¹ • spin 0
  simp only [hy, Pi.zero_apply]

end Problem
end Spin

/-- A real tail solution depending continuously on its distinguished
    coordinate. The row comparisons need only hold off that coordinate. -/
theorem continuous_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d V r : ι → ℝ} {A B : ι → ι → ℝ} {k : ι}
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (hr : ∀ i, 0 < r i) (hv : ∀ i, 0 ≤ V i) (hvk : V k = 0)
    (hv2 : ∀ i, i ≠ k → (V i)^2 * ((d i)^2 + (∑ j, |A i j|)^2) ≤ (d i)^2)
    (hcon : ∀ i, i ≠ k → (∑ j, if j = k then (0 : ℝ) else max |A i j| (B i j) * r j) ≤
      9/10 * (d i + applyRow B V i) * r i) :
    ∃ y : ℝ → ι → ℝ, Continuous y ∧ (∀ x, y x k = x) ∧ y 0 = 0 ∧
      (∀ x i, V i ≤ 1 / Real.sqrt (1 + (y x i)^2)) ∧
      ∀ x i, i ≠ k →
        (d i + applyRow B (fun j => 1 / Real.sqrt (1 + (y x j)^2)) i) * y x i =
          applyRow A (fun j => (1 / Real.sqrt (1 + (y x j)^2)) * y x j) i := by
  let P : Spin.Problem ι := ⟨d, V, r, A, B, k, hd, hB, hr, hv, hvk, hv2, hcon⟩
  obtain ⟨Z, hc, hfix, huniq⟩ := Spin.fixed_family P.step P.step_cont P.contract
  refine ⟨fun x => P.gap x (Z x), P.gap_cont hc, ?_, ?_, fun x i => P.lower_tau x (Z x) i, ?_⟩
  · intro x
    exact if_pos (show k = P.k from rfl)
  · obtain ⟨z, hz, hy⟩ := P.at_zero
    change P.gap 0 (Z 0) = 0
    rw [← huniq 0 z hz]
    exact hy
  · intro x i hi
    have he : P.mass x (Z x) i * P.gap x (Z x) i = P.field x (Z x) i := by
      rw [Spin.Problem.gap, if_neg (show i ≠ P.k from hi),
        mul_div_cancel₀ _ (P.mass_pos x (Z x) i).ne']
    obtain ⟨ht, hu⟩ := P.recover (hfix x)
    rw [Spin.Problem.mass, Spin.Problem.field, ht, hu] at he
    exact he

#print axioms Spin.Problem.contract
#print axioms Spin.Problem.recover
#print axioms continuous_tail

end
end Gap
