import LocalLimit
import BranchRemainder
import OnsetLocal

namespace Gap.Local
open scoped Matrix
open Filter Topology
open Onset.Branch (G J K cubicAt slopeAt continuous_K remainder continuous_J
  local_unique base_det normalized_unique baseState Holds coupling T)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 1100

variable {r : ℝ} {ξ z : Vec}

def signs (v : Vec) : Prop :=
  ∀ i, (i.val < 5 → 0 < v i) ∧ (5 ≤ i.val → v i < 0)

def coefficient (r : ℝ) (ξ z : Vec) : ℝ := Real.sqrt (-slopeAt ξ z / cubicAt r ξ z)

lemma near_signs (r : ℝ) (h : signs ξ) :
    ∀ᶠ p : ℝ × State × State in 𝓝 (r,base ξ,base ξ), signs p.2.1.1 := by
  unfold signs
  apply Filter.eventually_all.mpr
  intro i
  have hc : Continuous (fun p : ℝ × State × State => p.2.1.1 i) :=
    (continuous_apply i).comp continuous_snd.fst.fst
  by_cases hi : i.val < 5
  · have hh : ∀ᶠ p : ℝ × State × State in 𝓝 (r,base ξ,base ξ), 0 < p.2.1.1 i :=
      (isOpen_lt continuous_const hc).mem_nhds ((h i).1 hi)
    exact hh.mono fun _ hp => ⟨fun _ => hp,fun hn => (not_le.mpr hi hn).elim⟩
  have hh : ∀ᶠ p : ℝ × State × State in 𝓝 (r,base ξ,base ξ), p.2.1.1 i < 0 :=
    (isOpen_lt hc continuous_const).mem_nhds ((h i).2 (le_of_not_gt hi))
  exact hh.mono fun _ hp => ⟨fun hf => (hi hf).elim,fun _ => hp⟩

def errorTerm (r : ℝ) (ξ z : Vec) (p : ℝ × State × State) :=
  K r ξ z (p.1-r,secant (base ξ) p)

lemma uniform_error (hm : (J r (base ξ) (base ξ)).det ≠ 0) (z : Vec) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℝ × State × State in 𝓝 (r,base ξ,base ξ),
      |errorTerm r ξ z p| ≤ C := by
  let p := (r,base ξ,base ξ)
  have hu : ContinuousAt (errorTerm r ξ z) p :=
    (continuous_K r ξ z).continuousAt.comp
      ((continuousAt_fst.sub continuousAt_const).prod (cont_secant hm))
  refine ⟨|errorTerm r ξ z p|+1, by positivity,?_⟩
  exact (hu.abs.eventually (gt_mem_nhds (lt_add_one |errorTerm r ξ z p|))).mono (fun _ h => le_of_lt h)

lemma amplitude {l C : ℝ} {a : State}
    (hs : slopeAt ξ z < 0) (hb : 0 < cubicAt r ξ z)
    (hz : (Onset.eisM r)ᵀ *ᵥ z = 0)
    (hr : G r (base ξ) = 0) (hg : G l a = 0) (hl : r < l)
    (hq : 0 ≤ a.2.2) (hd : (J l a (base ξ)).det ≠ 0)
    (herr : |errorTerm r ξ z (l,a,a)| ≤ C) :
    |Real.sqrt a.2.2 - coefficient r ξ z * Real.sqrt (l-r)| ≤
      (C / cubicAt r ξ z / coefficient r ξ z) * ((l-r) * Real.sqrt (l-r)) := by
  have hp := sub_pos.mpr hl
  have hκ : 0 < coefficient r ξ z := Real.sqrt_pos.2 (div_pos (neg_pos.mpr hs) hb)
  refine Pivot.sqrt_remainder (Real.sqrt_nonneg _) hκ (Real.sqrt_pos.2 hp)
    (Real.sq_sqrt hp.le) ?_
  let w := secant (base ξ) (l,a,a)
  have hw : a = base ξ + (l-r) • w := secant_eq hr hg hd
  have hh : G (r+(l-r)) (base ξ + (l-r) • w) = 0 := by
    rw [← hw,show r+(l-r) = l by ring,hg]
  have rem := remainder (s := w) (δ := l-r) hz hh
  have hq' : a.2.2 = (l-r)*w.2.2 := by
    exact (congrArg (fun p : State => p.2.2) hw).trans (zero_add _)
  rw [← hq'] at rem
  have hid : cubicAt r ξ z * ((Real.sqrt a.2.2)^2 - (coefficient r ξ z)^2 * (l-r)) =
      -(l-r)^2 * K r ξ z (l-r,w) := by
    rw [Real.sq_sqrt hq,coefficient,Real.sq_sqrt (div_pos (neg_pos.mpr hs) hb).le,
      mul_sub,← mul_assoc,mul_div_cancel₀ _ hb.ne']
    linarith only [rem]
  apply (mul_le_mul_iff_of_pos_left hb).mp
  rw [show ∀ u : ℝ, cubicAt r ξ z * |u| = |cubicAt r ξ z * u| from
    fun u => by rw [abs_mul,abs_of_pos hb],hid,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _),
    ← mul_assoc,mul_div_cancel₀ _ hb.ne',mul_comm C]
  exact mul_le_mul_of_nonneg_left herr (sq_nonneg _)

def regular (b : State) (p : ℝ × State × State) : Prop := (chord b p).det ≠ 0

lemma regular_at (b a : State) (l : ℝ) (h : regular b (l,a,a)) : (J l a b).det ≠ 0 := by
  unfold regular at h
  rw [show chord b (l,a,a) = J l a b from rfl] at h
  exact h

lemma regular_near {b : State} (h : (J r b b).det ≠ 0) :
    ∀ᶠ p in 𝓝 (r,b,b), regular b p := by
  have hc : Continuous (fun p : ℝ × State × State => J p.1 p.2.1 b) :=
    continuous_J.comp (continuous_fst.prod_mk (continuous_snd.fst.prod_mk continuous_const))
  exact nonsing_near (chord b) (r,b,b) hc (J r b b) h rfl

theorem branch_estimate
    (hl : Holds coupling ((T : ℝ)*r)) (hξ : G r (base ξ) = 0)
    (hz : (Onset.eisM r)ᵀ *ᵥ z = 0)
    (hs : slopeAt ξ z < 0) (hb : 0 < cubicAt r ξ z) (hsg : signs ξ)
    (honly : ∀ a ∈ box, G r a = 0 → a = base ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ l in 𝓝 r, r < l → 0 ≤ l → l ≤ 2 →
      ∀ a ∈ box, system l a → signs a.1 ∧
      |Real.sqrt a.2.2 - coefficient r ξ z * Real.sqrt (l-r)| ≤ C * ((l-r) * Real.sqrt (l-r)) ∧
      ∀ a' ∈ box, system l a' → a = a' := by
  have hm : (J r (base ξ) (base ξ)).det ≠ 0 := by
    rw [show base ξ = baseState ξ by rfl]
    exact base_det hl hz hb
  obtain ⟨C,hC,herr⟩ := uniform_error hm z
  have hu : ∀ᶠ p : ℝ × State × State in 𝓝 (r,base ξ,base ξ), G p.1 p.2.1 = G p.1 p.2.2 →
      p.2.1 = p.2.2 := local_unique hl hz hb
  have hJ := regular_near hm
  have hκ : 0 < coefficient r ξ z := Real.sqrt_pos.2 (div_pos (neg_pos.mpr hs) hb)
  refine ⟨C / cubicAt r ξ z / coefficient r ξ z,by positivity,?_⟩
  have hh := localize honly (Filter.eventually_iff.mp
    ((near_signs r hsg).and (hJ.and (herr.and hu))))
  filter_upwards [hh] with l hh
  intro h h0 h2 a ha hf
  have hg := (sys_iff _ _).mp hf
  obtain ⟨hg1,hg2,hg3,_⟩ := hh h0 h2 a ha hg a ha hg
  refine ⟨hg1,amplitude hs hb hz hξ hg h ha.2.2.1 (regular_at (base ξ) a l hg2) hg3,?_⟩
  intro a' ha' hf'
  have hg' := (sys_iff _ _).mp hf'
  exact (hh h0 h2 a ha hg a' ha' hg').2.2.2 (hg.trans hg'.symm)

#print axioms uniform_error
#print axioms amplitude
#print axioms branch_estimate
end
end Gap.Local
