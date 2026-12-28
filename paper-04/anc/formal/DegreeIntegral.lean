import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.FundThmCalculus

/- The Jacobian determinant is a sum of directional derivatives. Expanding
   the product rule, the mixed partials cancel in pairs of permutations. -/
namespace Gap.Degree
open Finset Equiv Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pd (f : (ι → ℝ) → ℝ) (j : ι) (x : (ι → ℝ)) := fderiv ℝ f x (Pi.single j 1)

def jac (F : (ι → (ι → ℝ) → ℝ)) (x : (ι → ℝ)) : Matrix ι ι ℝ :=
  Matrix.of fun i j => pd (F i) j x

def flux (F : (ι → (ι → ℝ) → ℝ)) (k : ι) (σ : Perm ι) (x : (ι → ℝ)) : ℝ :=
  F k x * ∏ i ∈ univ.erase k, pd (F i) (σ i) x

def sgn (σ : Perm ι) : ℝ := ((Perm.sign σ : ℤ) : ℝ)

variable {F : (ι → (ι → ℝ) → ℝ)} {f : (ι → ℝ) → ℝ}

lemma smooth_pd (hf : ContDiff ℝ ⊤ f) (j : ι) :
    ContDiff ℝ ⊤ (pd f j) :=
  (hf.fderiv_right (m := ⊤) le_top).clm_apply contDiff_const

lemma smooth_flux (hF : ∀ i, ContDiff ℝ ⊤ (F i)) (k : ι) (σ : Perm ι) :
    ContDiff ℝ ⊤ (flux F k σ) :=
  (hF k).mul <| contDiff_prod fun i _ => smooth_pd (hF i) (σ i)

lemma continuous_det (hF : ∀ i, ContDiff ℝ ⊤ (F i)) :
    Continuous fun x => (jac F x).det :=
  (continuous_matrix (f := jac F) fun i j => (smooth_pd (hF i) j).continuous).matrix_det

lemma pd_comm (hf : ContDiff ℝ ⊤ f) (j k : ι) (x : (ι → ℝ)) :
    pd (pd f j) k x = pd (pd f k) j x := by
  have h := (hf.fderiv_right (m := ⊤) le_top).differentiable le_top x
  have hh (a b : ι) :
      pd (pd f a) b x = fderiv ℝ (fderiv ℝ f) x (Pi.single b 1) (Pi.single a 1) := by
    unfold pd
    rw [fderiv_clm_apply h (differentiableAt_const _)]
    simp
  rw [hh,hh]
  exact second_derivative_symmetric (fun y => (hf.differentiable le_top y).hasFDerivAt)
    h.hasFDerivAt _ _

def mixed (F : (ι → (ι → ℝ) → ℝ)) (k j : ι) (x : (ι → ℝ)) (σ : Perm ι) : ℝ :=
  (∏ i ∈ (univ.erase k).erase j, pd (F i) (σ i) x) *
    pd (pd (F j) (σ j)) (σ k) x

lemma sum_mixed (hF : ∀ i, ContDiff ℝ ⊤ (F i)) {k j : ι} (hkj : k ≠ j) (x : (ι → ℝ)) :
    (∑ σ : Perm ι, sgn σ * mixed F k j x σ) = 0 := by
  have hswap (σ : Perm ι) : mixed F k j x (σ * swap k j) = mixed F k j x σ := by
    unfold mixed
    simp only [Perm.mul_apply, swap_apply_left, swap_apply_right]
    rw [pd_comm (hF j) (σ k) (σ j)]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    rw [swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1]
  have hs (σ : Perm ι) : sgn (σ * swap k j) = -sgn σ := by
    simp [sgn, Perm.sign_mul, Perm.sign_swap hkj]
  have h : (∑ σ : Perm ι, sgn σ * mixed F k j x σ) =
      -(∑ σ : Perm ι, sgn σ * mixed F k j x σ) := by
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight (swap k j)) _ _ fun σ => ?_
    change _ = -(sgn (σ * swap k j) * mixed F k j x (σ * swap k j))
    rw [hs,hswap,neg_mul,neg_neg]
  linarith only [h]

lemma flux_pd (hF : ∀ i, ContDiff ℝ ⊤ (F i)) (k : ι) (x : (ι → ℝ)) (σ : Perm ι) :
    pd (flux F k σ) (σ k) x =
      F k x * (∑ j ∈ univ.erase k, mixed F k j x σ) +
      ∏ i, pd (F i) (σ i) x := by
  let g (i : ι) := pd (F i) (σ i)
  have hg (i : ι) := smooth_pd (hF i) (σ i)
  have hp : ContDiff ℝ ⊤ (fun y => ∏ i ∈ univ.erase k, g i y) :=
    contDiff_prod fun i _ => hg i
  change fderiv ℝ (fun y => F k y * ∏ i ∈ univ.erase k, g i y) x (Pi.single (σ k) 1) = _
  rw [fderiv_mul (hF k |>.differentiable le_top x) (hp.differentiable le_top x),
    fderiv_finset_prod (g := g) (fun i _ => (hg i).differentiable le_top x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.sum_apply]
  rw [← mul_prod_erase univ (fun i => pd (F i) (σ i) x) (mem_univ k)]
  exact congrArg (fun a => F k x * (∑ j ∈ univ.erase k, mixed F k j x σ) + a)
    (mul_comm _ _)

/-- A coordinate formula for the Piola identity in divergence form. -/
theorem det_eq_divergence (hF : ∀ i, ContDiff ℝ ⊤ (F i)) (k : ι) (x : (ι → ℝ)) :
    (jac F x).det = ∑ σ : Perm ι, sgn σ * pd (flux F k σ) (σ k) x := by
  simp_rw [flux_pd hF, mul_add, sum_add_distrib]
  have hm : (∑ σ : Perm ι, sgn σ * (F k x * ∑ j ∈ univ.erase k, mixed F k j x σ)) = 0 := by
    simp_rw [mul_left_comm (sgn _) (F k x), mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    rw [← mul_sum, sum_mixed hF (mem_erase.mp hj).1.symm, mul_zero]
  rw [hm,zero_add,← Matrix.det_transpose,Matrix.det_apply']
  rfl

#print axioms det_eq_divergence
end
end Gap.Degree

/- Two smooth maps with the same constant values on corresponding outer
   slabs have equal integrals of the signed Jacobian. Change one row at
   a time and integrate the divergence of a compactly supported field. -/
namespace Gap.Degree
open Finset Equiv Matrix MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def box (R : ℝ) : Set (ι → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-R) R

omit [DecidableEq ι] [Fintype ι] in
lemma compact_box (R : ℝ) : IsCompact (box (ι := ι) R) :=
  isCompact_univ_pi fun _ => isCompact_Icc

omit [DecidableEq ι] [Fintype ι] in
lemma mem_box {x : (ι → ℝ)} {R : ℝ} : x ∈ box R ↔ ∀ i, |x i| ≤ R := by
  constructor
  · exact fun hx i => abs_le.mpr (hx i (Set.mem_univ i))
  · exact fun hx i _ => abs_le.mp (hx i)

structure Slab (F : (ι → (ι → ℝ) → ℝ)) (R : ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ⊤ (F i)
  flat : ∀ i x, R < |x i| → ∀ j, pd (F i) j x = 0

variable {F G : (ι → (ι → ℝ) → ℝ)} {R : ℝ}

lemma Slab.integrable (h : Slab F R) : Integrable (fun x => (jac F x).det) := by
  apply (continuous_det h.smooth).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (compact_box R) fun x hx => ?_
  rw [mem_box] at hx
  push_neg at hx
  obtain ⟨i,hi⟩ := hx
  exact Matrix.det_eq_zero_of_row_eq_zero i (h.flat i x hi)

lemma pd_integrable {f : (ι → ℝ) → ℝ} (h : ContDiff ℝ ⊤ f) (hc : HasCompactSupport f) (j : ι) :
    Integrable (pd f j) :=
  (smooth_pd h j).continuous.integrable_of_hasCompactSupport
    (hc.fderiv_apply ℝ (Pi.single j 1))

lemma pd_integral_zero {f : (ι → ℝ) → ℝ} (h : ContDiff ℝ ⊤ f) (hc : HasCompactSupport f) (j : ι) :
    (∫ x, pd f j x) = 0 := by
  have hm := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : (ι → ℝ) => (1 : ℝ)) (g := f) (v := Pi.single j 1)
    (by simp) (by simpa [pd] using pd_integrable h hc j)
    (by simpa using h.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (differentiable_const _) (h.differentiable le_top)
  simpa [pd] using hm

lemma zero_row (hF : ∀ i, ContDiff ℝ ⊤ (F i)) (k : ι)
    (hk : ∀ x : (ι → ℝ), R < |x k| → F k x = 0)
    (hf : ∀ i, i ≠ k → ∀ x : (ι → ℝ), R < |x i| → ∀ j, pd (F i) j x = 0) :
    (∫ x, (jac F x).det) = 0 := by
  have hc (σ : Perm ι) : HasCompactSupport (flux F k σ) := by
    refine HasCompactSupport.intro (compact_box R) fun x hx => ?_
    rw [mem_box] at hx
    push_neg at hx
    obtain ⟨i,hi⟩ := hx
    unfold flux
    by_cases e : i = k
    · subst i
      rw [hk x hi,zero_mul]
    · rw [prod_eq_zero (mem_erase.mpr ⟨e,mem_univ i⟩) (hf i e x hi (σ i)),mul_zero]
  simp_rw [det_eq_divergence hF k]
  rw [integral_finset_sum _ (fun σ _ =>
    (pd_integrable (smooth_flux hF k σ) (hc σ) (σ k)).const_mul (sgn σ))]
  refine sum_eq_zero fun σ _ => ?_
  rw [integral_mul_left, pd_integral_zero (smooth_flux hF k σ) (hc σ),mul_zero]

lemma integral_one_row (hF : Slab F R) (hG : Slab G R) (k : ι)
    (hs : ∀ i, i ≠ k → F i = G i)
    (hk : ∀ x : (ι → ℝ), R < |x k| → F k x = G k x) :
    (∫ x, (jac F x).det) = ∫ x, (jac G x).det := by
  let H : (ι → (ι → ℝ) → ℝ) := fun i => if i = k then (fun x => F k x - G k x) else F i
  have he (i : ι) (hi : i ≠ k) : H i = F i := if_neg hi
  have he' : H k = fun x => F k x - G k x := if_pos rfl
  have hd (x : (ι → ℝ)) : (jac H x).det = (jac F x).det - (jac G x).det := by
    rw [← Matrix.det_transpose,← Matrix.det_transpose (jac F x),
      ← Matrix.det_transpose (jac G x), Matrix.det_apply',Matrix.det_apply',
      Matrix.det_apply',← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply,jac,Matrix.of_apply,← mul_sub]
    congr 1
    have ha (U : (ι → (ι → ℝ) → ℝ)) : (∏ i, pd (U i) (σ i) x) =
        pd (U k) (σ k) x * ∏ i ∈ univ.erase k, pd (U i) (σ i) x :=
      (mul_prod_erase univ (fun i => pd (U i) (σ i) x) (mem_univ k)).symm
    have hp : (∏ i ∈ univ.erase k, pd (H i) (σ i) x) =
        ∏ i ∈ univ.erase k, pd (F i) (σ i) x := by
      refine prod_congr rfl fun i hi => ?_
      rw [he i (mem_erase.mp hi).1]
    have hq : (∏ i ∈ univ.erase k, pd (G i) (σ i) x) =
        ∏ i ∈ univ.erase k, pd (F i) (σ i) x := by
      refine prod_congr rfl fun i hi => ?_
      rw [hs i (mem_erase.mp hi).1]
    rw [ha H,ha F,ha G,hp,hq,← sub_mul,he']
    unfold pd
    rw [fderiv_sub ((hF.smooth k).differentiable le_top x)
      ((hG.smooth k).differentiable le_top x),ContinuousLinearMap.sub_apply]
  rw [← sub_eq_zero,← integral_sub hF.integrable hG.integrable]
  simp_rw [← hd]
  refine zero_row (R := R) ?_ k ?_ ?_
  · intro i
    by_cases hi : i = k
    · subst i
      rw [he']
      exact (hF.smooth k).sub (hG.smooth k)
    rw [he i hi]
    exact hF.smooth i
  · intro x hx
    rw [he']
    exact sub_eq_zero.mpr (hk x hx)
  · intro i hi
    rw [he i hi]
    exact hF.flat i

theorem integral_eq (hF : Slab F R) (hG : Slab G R)
    (he : ∀ i (x : (ι → ℝ)), R < |x i| → F i x = G i x) :
    (∫ x, (jac F x).det) = ∫ x, (jac G x).det := by
  let H (s : Finset ι) (i : ι) := if i ∈ s then F i else G i
  have hh (s : Finset ι) : Slab (H s) R := by
    constructor
    · intro i
      by_cases e : i ∈ s
      · simpa [H,e] using hF.smooth i
      · simpa [H,e] using hG.smooth i
    · intro i x hx
      by_cases e : i ∈ s
      · simpa [H,e] using hF.flat i x hx
      · simpa [H,e] using hG.flat i x hx
  have step (s : Finset ι) : (∫ x, (jac (H s) x).det) = ∫ x, (jac G x).det := by
    induction s using Finset.induction_on with
    | empty => simp [H]
    | @insert k s hk ih =>
      refine (integral_one_row (hh (insert k s)) (hh s) k ?_ ?_).trans ih
      · intro i hi
        simp [H,hi]
      · intro x hx
        simpa [H,hk] using he k x hx
  simpa [H] using step univ

#print axioms integral_eq
end
end Gap.Degree

/- A smooth scalar truncation, increasing near zero and constant on
   each outer interval. The signed Jacobian of the truncated map is
   supported where all coordinates of the original map are small. -/
namespace Gap.Degree
open Finset Matrix MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

def weight (r t : ℝ) := expNegInvGlue (r^2 - t^2)
def clip (r t : ℝ) := ∫ s in (0:ℝ)..t, weight r s

lemma smooth_weight (r : ℝ) : ContDiff ℝ ⊤ (weight r) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

lemma clip_deriv (r t : ℝ) : HasDerivAt (clip r) (weight r t) t := by
  have hc := (smooth_weight r).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

lemma smooth_clip (r : ℝ) : ContDiff ℝ ⊤ (clip r) := by
  refine contDiff_top_iff_deriv.mpr ⟨fun t => (clip_deriv r t).differentiableAt,?_⟩
  rw [show deriv (clip r) = weight r by funext t; exact (clip_deriv r t).deriv]
  exact smooth_weight r

lemma weight_zero {r t : ℝ} (hr : 0 < r) (ht : r ≤ |t|) : weight r t = 0 := by
  exact expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr
    (by simpa only [← sq, sq_abs] using mul_self_le_mul_self hr.le ht))

lemma clip_eq {r a b : ℝ} (hr : 0 < r) (h : ∀ t ∈ Set.uIcc a b, r ≤ |t|) :
    clip r a = clip r b := by
  have he : (∫ _ in a..b, (0:ℝ)) = clip r b - clip r a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
      simpa only [weight_zero hr (h t ht)] using clip_deriv r t) intervalIntegrable_const
  exact (sub_eq_zero.mp (by simpa using he.symm : clip r b - clip r a = 0)).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coord (i : ι) (x : (ι → ℝ)) := x i
def trim (r : ℝ) (F : (ι → (ι → ℝ) → ℝ)) (i : ι) := clip r ∘ F i

omit [Fintype ι] [DecidableEq ι] in
def Outward (F : (ι → (ι → ℝ) → ℝ)) (R : ℝ) : Prop :=
  ∀ i x, (R < x i → 1 ≤ F i x) ∧ (x i < -R → F i x ≤ -1)

variable {F : (ι → (ι → ℝ) → ℝ)} {r R : ℝ}

lemma jac_coord (x : (ι → ℝ)) : jac coord x = (1 : Matrix ι ι ℝ) := by
  ext i j
  change fderiv ℝ (fun x : (ι → ℝ) => x i) x (Pi.single j 1) = _
  rw [(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
  simp [Pi.single_apply, Matrix.one_apply]

lemma jac_trim (h : ∀ i, ContDiff ℝ ⊤ (F i)) (r : ℝ) (x : (ι → ℝ)) :
    jac (trim r F) x = Matrix.diagonal (fun i => weight r (F i x)) * jac F x := by
  ext i j
  rw [Matrix.diagonal_mul]
  change fderiv ℝ (clip r ∘ F i) x (Pi.single j 1) = _
  rw [((clip_deriv r (F i x)).comp_hasFDerivAt x ((h i).differentiable le_top x).hasFDerivAt).fderiv]
  rfl

lemma trim_slab (h : ∀ i, ContDiff ℝ ⊤ (F i)) (ho : Outward F R)
    (hr : 0 < r) (hr1 : r ≤ 1) : Slab (trim r F) R := by
  refine ⟨fun i => (smooth_clip r).comp (h i),?_⟩
  intro i x hx j
  have hi : r ≤ |F i x| := by
    rcases lt_abs.mp hx with h' | h'
    · exact hr1.trans (((ho i x).1 h').trans (le_abs_self _))
    · have hn := (ho i x).2 (by linarith)
      exact hr1.trans ((show 1 ≤ -(F i x) by linarith).trans (neg_le_abs _))
  change jac (trim r F) x i j = 0
  rw [jac_trim h,Matrix.diagonal_mul,weight_zero hr hi,zero_mul]

omit [Fintype ι] [DecidableEq ι] in
lemma trim_eq (ho : Outward F R) (hR : 1 ≤ R)
    (hr : 0 < r) (hr1 : r ≤ 1) (i : ι) (x : (ι → ℝ)) (hx : R < |x i|) :
    trim r F i x = trim r coord i x := by
  refine clip_eq hr fun t ht => ?_
  change t ∈ Set.uIcc (F i x) (x i) at ht
  change min (F i x) (x i) ≤ t ∧ t ≤ max (F i x) (x i) at ht
  rcases lt_abs.mp hx with h' | h'
  · exact hr1.trans ((le_min ((ho i x).1 h') (hR.trans h'.le)).trans
      (ht.1.trans (le_abs_self _)))
  · have hn := (ho i x).2 (by linarith)
    have ht' : t ≤ -1 := ht.2.trans (max_le hn (by linarith))
    exact hr1.trans ((show 1 ≤ -t by linarith).trans (neg_le_abs _))

lemma positive (hR : 1 ≤ R) (hr : 0 < r) (hr1 : r ≤ 1)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    0 < ∫ x : (ι → ℝ), (jac (trim r coord) x).det := by
  have h (i : ι) : ContDiff ℝ ⊤ (coord i) := contDiff_apply ℝ ℝ i
  have ho : Outward (coord (ι := ι)) R := fun i x =>
    ⟨fun hx => hR.trans hx.le, fun hx => hx.le.trans (neg_le_neg hR)⟩
  have hs := trim_slab h ho hr hr1
  have he (x : ι → ℝ) : (jac (trim r coord) x).det = ∏ i, weight r (x i) := by
    rw [jac_trim h,jac_coord,Matrix.mul_one,Matrix.det_diagonal]
    rfl
  apply integral_pos_of_integrable_nonneg_nonzero (x := 0) (continuous_det hs.smooth) hs.integrable
  · intro x
    change 0 ≤ (jac (trim r coord) x).det
    rw [he]
    exact prod_nonneg fun i _ => expNegInvGlue.nonneg _
  · rw [he]
    apply ne_of_gt
    apply prod_pos
    intro i _
    exact expNegInvGlue.pos_of_pos (by simp [sq_pos_of_pos hr])

/-- If no zero in the box has nonnegative Jacobian, sufficiently small
    values in the box can only occur where the determinant is negative. -/
lemma small_values (h : ∀ i, ContDiff ℝ ⊤ (F i)) (R : ℝ)
    (hne : ∀ x : (ι → ℝ), (∀ i, F i x = 0) → (jac F x).det < 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x ∈ box R, (∀ i, |F i x| ≤ r) → (jac F x).det < 0 := by
  let K := box (ι := ι) R ∩ {x | 0 ≤ (jac F x).det}
  let Y : (ι → ℝ) → (ι → ℝ) := fun x i => F i x
  have hc : IsCompact K := (compact_box R).inter_right (isClosed_le continuous_const (continuous_det h))
  have hy : Continuous Y := continuous_pi fun i => (h i).continuous
  have hn : (0 : (ι → ℝ)) ∈ (Y '' K)ᶜ := by
    rintro ⟨x,hx,hz⟩
    exact (hne x (fun i => congrFun hz i)).not_le hx.2
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp (hc.image hy).isClosed.isOpen_compl _ hn
  refine ⟨min (ε/2) 1, lt_min (by linarith) zero_lt_one, min_le_right _ _, ?_⟩
  intro x hx hs
  by_contra! he
  have hyx : Y x ∈ Metric.ball (0 : (ι → ℝ)) ε := by
    rw [Metric.mem_ball,dist_zero_right]
    apply lt_of_le_of_lt _ (show ε / 2 < ε by linarith)
    apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ ε / 2)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact (hs i).trans (min_le_left _ _)
  exact hb hyx ⟨x,⟨hx,he⟩,rfl⟩

/-- A smooth real map pointing out on the outer slabs has a zero where
    the Jacobian determinant is nonnegative. -/
theorem outward_zero (h : ∀ i, ContDiff ℝ ⊤ (F i)) (ho : Outward F R) (hR : 1 ≤ R) :
    ∃ x : (ι → ℝ), (∀ i, F i x = 0) ∧ 0 ≤ (jac F x).det := by
  by_contra! hn
  obtain ⟨r,hr,hr1,hs⟩ := small_values h R hn
  have ht := trim_slab h ho hr hr1
  have hc (i : ι) : ContDiff ℝ ⊤ (coord i) := contDiff_apply ℝ ℝ i
  have ho' : Outward (coord (ι := ι)) R := fun i x =>
    ⟨fun hx => hR.trans hx.le, fun hx => hx.le.trans (neg_le_neg hR)⟩
  have he := integral_eq ht (trim_slab hc ho' hr hr1) (trim_eq ho hR hr hr1)
  have hnp : (∫ x, (jac (trim r F) x).det) ≤ 0 := by
    apply integral_nonpos
    intro x
    change (jac (trim r F) x).det ≤ 0
    by_cases hx : x ∈ box R
    · rw [jac_trim h,Matrix.det_mul,Matrix.det_diagonal]
      by_cases hb : ∀ i, |F i x| ≤ r
      · exact mul_nonpos_of_nonneg_of_nonpos
          (prod_nonneg fun i _ => expNegInvGlue.nonneg _) (hs x hx hb).le
      push_neg at hb
      obtain ⟨i,hi⟩ := hb
      rw [prod_eq_zero (mem_univ i) (weight_zero hr hi.le),zero_mul]
    rw [mem_box] at hx
    push_neg at hx
    obtain ⟨i,hi⟩ := hx
    exact le_of_eq (Matrix.det_eq_zero_of_row_eq_zero i (ht.flat i x hi))
  exact (positive hR hr hr1 ι).not_le (he ▸ hnp)

#print axioms outward_zero
end
end Gap.Degree
