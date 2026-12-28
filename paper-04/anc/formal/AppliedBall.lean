import PivotSpinBase
import Eight

/- A preconditioned local contraction in the maximum norm. Interior
   slack even proves surjectivity of the proposed preconditioner. -/
namespace Gap.Applied
open Finset Filter Topology Matrix Metric
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

lemma fixed {X : Type*} [MetricSpace X] [CompleteSpace X] (x : X)
    (F : X → X) {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1)
    (hd : ∀ a b, dist (F a) (F b) ≤ k * dist a b) :
    ∃ z, F z = z ∧ ∀ w, F w = w → w = z := by
  have hL : LipschitzWith ⟨k,hk⟩ F := LipschitzWith.of_dist_le_mul hd
  have hC : CauchySeq (fun n : ℕ => F^[n] x) :=
    cauchySeq_of_le_geometric k (dist x (F x)) hk' (hL.dist_iterate_succ_le_geometric x)
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hC
  have he : F z = z := by
    refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mp ?_) hz
    simp only [Function.iterate_succ' F]
    exact (hL.continuous.tendsto z).comp hz
  refine ⟨z,he,?_⟩
  intro w hw
  have h := hd w z
  rw [hw,he] at h
  by_contra hn
  exact (mul_lt_of_lt_one_left (dist_pos.mpr hn) hk').not_le h

variable {ι : Type*} [Fintype ι] {r : ℝ} {c H q : ι → ℝ}
abbrev V (ι : Type*) := ι → ℝ

lemma on_ball (hr : 0 < r) (F : V ι → V ι)
    (hmap : ∀ z ∈ closedBall c r, F z ∈ closedBall c r)
    {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1)
    (hd : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r, dist (F x) (F y) ≤ k * dist x y) :
    ∃ z ∈ closedBall c r, F z = z ∧ ∀ w ∈ closedBall c r, F w = w → w = z := by
  let T : closedBall c r → closedBall c r := fun x => ⟨F x, hmap x x.2⟩
  letI : CompleteSpace (closedBall c r) := IsClosed.completeSpace_coe
    (show IsClosed {x | dist x c ≤ r} from isClosed_le (continuous_id.dist continuous_const) continuous_const)
  let x : closedBall c r := ⟨c,mem_closedBall_self hr.le⟩
  obtain ⟨z,he,hu⟩ := fixed x T hk hk' (fun a b => hd _ a.2 _ b.2)
  exact ⟨z,z.2,congrArg Subtype.val he,fun w hw hf =>
    congrArg Subtype.val (hu ⟨w,hw⟩ (Subtype.ext hf))⟩

def step (R : Matrix ι ι ℝ) (f : V ι → V ι) (x : V ι) := x - R *ᵥ f x

lemma onto [DecidableEq ι] (R : Matrix ι ι ℝ) (f : V ι → V ι)
    (hr : 0 < r) {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1)
    (hmap : ∀ z ∈ closedBall c r, dist (step R f z) c ≤ k * r)
    (hd : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r,
      dist (step R f x) (step R f y) ≤ k * dist x y) :
    Function.Surjective R.mulVec := by
  intro v
  let a := (r - k*r) / (‖v‖+1)
  have ht := mul_lt_of_lt_one_left hr hk'
  have ha : 0 < a := div_pos (sub_pos.mpr ht) (by positivity)
  have hh : ‖a • v‖ ≤ r - k*r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity : ‖v‖+1 ≠ 0)
  let G := fun x => step R f x + a • v
  have hm (x : V ι) (hx : x ∈ closedBall c r) : G x ∈ closedBall c r := by
    apply mem_closedBall.mpr
    apply (dist_triangle _ (step R f x) _).trans
    change dist (step R f x + a • v) (step R f x) + _ ≤ r
    rw [dist_eq_norm,add_sub_cancel_left]
    linarith only [hh,hmap x hx]
  obtain ⟨z,_,he,_⟩ := on_ball hr G hm hk hk' (fun x hx y hy => by
    dsimp only [G]; rw [dist_add_right]; exact hd x hx y hy)
  have he' : R *ᵥ f z = a • v := by
    change z - R *ᵥ f z + a • v = z at he
    have hh' : z - R *ᵥ f z = z - a • v := eq_sub_of_add_eq he
    exact sub_right_inj.mp hh'
  exact ⟨a⁻¹ • f z, by rw [Matrix.mulVec_smul,he',inv_smul_smul₀ ha.ne']⟩

theorem local_root [DecidableEq ι] (R : Matrix ι ι ℝ) (f : V ι → V ι)
    (hr : 0 < r) (hne : ∃ i, r < |c i|) (hp : ∀ i, 0 ≤ q i)
    (hc : ∀ i, dist (step R f c i) (c i) ≤ H i)
    (hbudget : ∀ i, H i + q i * r < r)
    (hlip : ∀ x ∈ closedBall c r, ∀ y ∈ closedBall c r,
      ∀ i, dist (step R f x i) (step R f y i) ≤ q i * dist x y) :
    ∃ z ∈ closedBall c r, z ≠ 0 ∧ f z = 0 ∧ ∀ y ∈ closedBall c r, f y = 0 → y = z := by
  obtain ⟨j,hj⟩ := hne
  let cost := fun i => H i + q i * r
  obtain ⟨i,_,hi⟩ := exists_max_image univ cost ⟨j,mem_univ j⟩
  let k := cost i / r
  have bound (t : ι) : cost t ≤ k * r := by
    rw [show k * r = cost i from div_mul_cancel₀ _ hr.ne']
    exact hi t (mem_univ _)
  have hq (t : ι) : q t ≤ k := by
    apply (mul_le_mul_iff_of_pos_right hr).mp
    exact le_trans (le_add_of_nonneg_left (dist_nonneg.trans (hc t))) (bound t)
  have hk := (hp i).trans (hq i)
  have hk' : k < 1 := (div_lt_one hr).mpr (hbudget i)
  have hd (x : V ι) (hx : x ∈ closedBall c r) (y : V ι) (hy : y ∈ closedBall c r) :
      dist (step R f x) (step R f y) ≤ k * dist x y :=
    (dist_pi_le_iff (mul_nonneg hk dist_nonneg)).mpr (fun t =>
      (hlip x hx y hy t).trans (mul_le_mul_of_nonneg_right (hq t) dist_nonneg))
  have hm (x : V ι) (hx : x ∈ closedBall c r) : dist (step R f x) c ≤ k*r := by
    apply (dist_pi_le_iff (mul_nonneg hk hr.le)).mpr
    intro t
    apply (dist_triangle _ (step R f c t) _).trans
    rw [add_comm]
    exact (add_le_add (hc t) ((hlip x hx c (mem_closedBall_self hr.le) t).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) (hp t)))).trans (bound t)
  have hiR := Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp
    (onto R f hr hk hk' hm hd))
  obtain ⟨z,hz,he,hu⟩ := on_ball hr (step R f) (fun x hx =>
    mem_closedBall.mpr ((hm x hx).trans (mul_le_of_le_one_left hr.le hk'.le))) hk hk' hd
  refine ⟨z,hz,?_,?_,fun y hy he => hu y hy (by simp [step,he])⟩
  · intro h
    have hdist := (dist_le_pi_dist z c j).trans (mem_closedBall.mp hz)
    simp [h, Real.dist_eq] at hdist
    exact hj.not_le hdist
  · apply hiR
    rw [Matrix.mulVec_zero]
    exact (sub_eq_self.mp he)

#print axioms fixed
#print axioms on_ball
#print axioms onto
#print axioms local_root
end
end Gap.Applied