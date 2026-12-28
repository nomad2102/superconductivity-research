import LocalEstimate
import OnsetBranch
import FiniteOnset

/- Local uniqueness and the square-root asymptotic at the eight-frequency
   threshold. A constant times δ √δ is the explicit big-O convention. -/
namespace Gap.Local
open Filter Topology
open Onset.Branch (G branch_data base_zero kernel_unique Holds coupling T slopeAt cubicAt)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

/-- All nonzero pairs of real and imaginary parts can be rotated onto the
    same real vector. Its zeroth entry is positive and controls the gap. -/
def OneOrbit (l : ℝ) (u : Vec) : Prop :=
  0 < u 0 ∧ signs u ∧ eight l u 0 ∧
  ∀ x y, eight l x y → x ≠ 0 ∨ y ≠ 0 →
    ∃ c s : ℝ, c^2 + s^2 = 1 ∧ ∀ i, x i = c * u i ∧ y i = s * u i

lemma orbit {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1157/1000)
    {a : State} (ha : a ∈ box) (hs : system l a) (hq : 0 < a.2.2)
    (hv : signs a.1) (huq : ∀ b ∈ box, system l b → a = b) :
    OneOrbit l (fun i => Real.sqrt a.2.2 * a.1 i) := by
  have hx := Real.sqrt_pos.2 hq
  refine ⟨by change 0 < Real.sqrt a.2.2 * a.1 0;rw [hs.2.2,mul_one];exact hx,?_,real_lift ha hs,?_⟩
  · intro i
    exact ⟨fun hi => mul_pos hx ((hv i).1 hi),
      fun hi => mul_neg_of_pos_of_neg hx ((hv i).2 hi)⟩
  intro x y he hn
  obtain ⟨b,hb,hf,_,c,s,hcs,hrot,hre⟩ := normalize hl hu he hn
  have heq := huq b hb hf
  subst b
  refine ⟨c,s,hcs,?_⟩
  intro i
  simp only [hre]
  constructor
  · linarith only [congrArg (fun a : ℝ => a * x i) hcs,
      congrArg (fun a : ℝ => a * s) (hrot i)]
  · linarith only [congrArg (fun a : ℝ => a * y i) hcs,
      congrArg (fun a : ℝ => a * c) (hrot i)]

theorem local_branch {r : ℝ} (hlo : 11562336601/10000000000 < r)
    (hhi : r < 11562336602/10000000000) (he : (Onset.eisM r).det = 0) :
    ∃ κ C : ℝ, 144846/100000 < κ ∧ κ < 144847/100000 ∧ 0 < C ∧
      ∀ᶠ l in 𝓝 r, r < l → ∃ u : Vec, OneOrbit l u ∧
      |u 0 - κ * Real.sqrt (l-r)| ≤ C * ((l-r) * Real.sqrt (l-r)) := by
  obtain ⟨ξ,z,hξ,hz,hξ0,_,hsg,ha,hb,hκ⟩ := branch_data hlo hhi he
  have hr : 0 ≤ r := by linarith only [hlo]
  have hu : r < 1157/1000 := by linarith only [hhi]
  have hc : Holds coupling ((T : ℝ)*r) := by
    norm_num [Holds,coupling,T]
    constructor <;> linarith only [hlo,hhi]
  have h0 : G r (base ξ) = 0 := base_zero hξ hξ0
  have hs : slopeAt ξ z < 0 := by linarith only [ha.2]
  have hp : 0 < cubicAt r ξ z := by linarith only [hb.1]
  have honly : ∀ a ∈ box, G r a = 0 → a = base ξ := by
    intro a hbox hG
    apply base_only hr hu.le (by rw [det_eq];exact he)
      (kernel_unique hc hξ hξ0) hbox
    exact (sys_iff _ _).mpr hG
  obtain ⟨C,hC,hh⟩ := branch_estimate hc h0 hz hs hp hsg honly
  obtain ⟨r',_,_,_,huniq,_,hex⟩ := finite_onset
  have hrr := huniq r hr he
  subst r'
  refine ⟨coefficient r ξ z,C,hκ.1,hκ.2,hC,?_⟩
  filter_upwards [hh,gt_mem_nhds hu] with l hl hhi'
  intro hrl
  have hl0 := hr.trans hrl.le
  have hl2 : l ≤ 2 := by linarith only [hhi']
  obtain ⟨u,hu0,hsol,_⟩ := hex l hrl hl2
  have hne : u ≠ 0 := fun hh => hu0.ne' (congrFun hh 0)
  obtain ⟨a,hbox,hf,hq,_⟩ := normalize hl0 hhi'.le hsol (Or.inl hne)
  obtain ⟨hsign,herr,hunique⟩ := hl hrl hl0 hl2 a hbox hf
  refine ⟨_,orbit hl0 hhi'.le hbox hf hq hsign hunique,?_⟩
  simpa only [hf.2.2,mul_one] using herr

#print axioms orbit
#print axioms local_branch
end
end Gap.Local
