import Below
import PivotBranch

/- The normalized state is (v,t,q), with y = √q v after phase rotation.
   Compactness controls all solutions, including those far from the origin. -/
namespace Gap.Local
open Finset Filter Topology
open Set (Icc)
open Separation (I)
open Window
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev Vec := I → ℝ
abbrev State := Vec × Vec × ℝ
def base (ξ : Vec) : State := (ξ,fun _ => 1,0)

def system (l : ℝ) (a : State) : Prop :=
  (∀ i, (eisD i + applyRow (eisB l) a.2.1 i) * a.1 i =
    applyRow (eisA l) (fun j => a.2.1 j * a.1 j) i) ∧
  (∀ i, (a.2.1 i)^2 * (1 + a.2.2 * (a.1 i)^2) = 1) ∧ a.1 0 = 1

def box : Set State :=
  Set.Icc (fun _ : I => (-1:ℝ)) (fun _ => 1) ×ˢ
    Set.Icc (fun _ : I => (0:ℝ)) (fun _ => 1) ×ˢ Set.Icc (0:ℝ) 7

theorem compact_box : IsCompact box :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem real_lift {l : ℝ} {a : State} (ha : a ∈ box) (h : system l a) :
    solves eisD (eisA l) (eisB l) (fun i => Real.sqrt a.2.2 * a.1 i) 0 := by
  let x : Vec := fun i => Real.sqrt a.2.2 * a.1 i
  have hq : 0 ≤ a.2.2 := ha.2.2.1
  have he : scale x 0 = a.2.1 := by
    funext i
    have h0 : 0 ≤ a.2.1 i := ha.2.1.1 i
    obtain ⟨hp,_,hh⟩ := scale_facts x 0 i
    have hw : (x i)^2 + ((0 : Vec) i)^2 = a.2.2 * (a.1 i)^2 := by
      simp [x,mul_pow,Real.sq_sqrt hq]
    rw [hw] at hh
    have hne : 0 < 1 + a.2.2 * (a.1 i)^2 := by positivity
    have hsq := mul_right_cancel₀ hne.ne' (hh.trans (h.2.1 i).symm)
    nlinarith only [hsq,hp,h0]
  change solves _ _ _ x _
  constructor
  · intro i
    change (eisD i + applyRow (eisB l) (scale x 0) i) * x i = _
    rw [he]
    calc
      _ = Real.sqrt a.2.2 * ((eisD i + applyRow (eisB l) a.2.1 i) * a.1 i) :=
        mul_left_comm _ _ _
      _ = _ := by
        rw [h.1 i]
        unfold applyRow
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        dsimp only [x]
        ring
  · intro i
    simp [applyRow]

theorem base_only {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1157/1000)
    (hdet : (linearization (diag eisD (eisB l)) (eisA l)).det = 0)
    {ξ : Vec} (hk : ∀ v : Vec, v 0 = 1 → (∀ i, D l i * v i = applyRow (eisA l) v i) → v = ξ)
    {a : State} (ha : a ∈ box) (h : system l a) : a = base ξ := by
  have hz := (exclude hl hu hdet.symm.le (real_lift ha h)).1
  have hx : Real.sqrt a.2.2 = 0 := by
    simpa only [h.2.2,mul_one,Pi.zero_apply] using congrFun hz 0
  have hq : a.2.2 = 0 := by rw [← Real.sq_sqrt (show 0 ≤ a.2.2 from ha.2.2.1),hx];norm_num
  have ht : a.2.1 = fun _ => 1 := by
    funext i
    have hp : 0 ≤ a.2.1 i := ha.2.1.1 i
    have hh := h.2.1 i
    rw [hq,zero_mul,add_zero,mul_one] at hh
    nlinarith
  have hv := hk a.1 h.2.2 (fun i => by simpa [ht,D,diag,applyRow] using h.1 i)
  exact Prod.ext hv (Prod.ext ht hq)

def representative (x y : Vec) (a : State) : Prop :=
  0 < a.2.2 ∧ ∃ c s : ℝ, c^2 + s^2 = 1 ∧
    (∀ i, c * y i - s * x i = 0) ∧
    ∀ i, Real.sqrt a.2.2 * a.1 i = c * x i + s * y i

theorem normalize {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1157 / 1000)
    {x y : Vec} (h : solves eisD (eisA l) (eisB l) x y) (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ a ∈ box, system l a ∧ representative x y a := by
  obtain ⟨hB,hu',hg,_,hr,_⟩ := closed_window hl hu
  let t := scale x y
  let m := fun i => Real.sqrt ((x i)^2 + (y i)^2)
  have hd (i : I) : 0 < eisD i := by unfold eisD; positivity
  have ht (i : I) : 0 < t i := (scale_facts x y i).1
  have ht1 (i : I) : t i ≤ 1 := (scale_facts x y i).2.1
  have hm (i : I) : 0 ≤ m i := Real.sqrt_nonneg _
  have hm2 (i : I) : (m i)^2 = (x i)^2 + (y i)^2 := Real.sq_sqrt (by positivity)
  have ht2 (i : I) : (t i)^2 * (1 + (m i)^2) = 1 := by
    rw [hm2]; exact (scale_facts x y i).2.2
  have hpr (i : I) := (vector_real i).2.1
  have hr0 : val R 0 = 1 := by rw [Window.val, show R 0 = 1000 by decide]; norm_num
  unfold E at hg hr
  obtain ⟨hgap,hlo⟩ := pivot_box (g := 251/100) (k := (0 : I)) hd hB ht ht1 hm hm2 ht2 h.1 h.2 hu'
    (fun i => (vector_real i).2.2.1) (fun i => (vector_real i).2.2.2.1)
    (fun i => (vector_real i).2.2.2.2.1) (fun i => (vector_real i).2.2.2.2.2) hg
  obtain ⟨hp,c,s,u,hcs,hhead,hrot,hre,hsq,he⟩ :=
    Pivot.rotate_real hB hpr hr0 hr hlo ht ht1 h.1 h.2 (hm 0) (hm2 0) hne
  let v := fun i => u i / m 0
  have hv (i : I) : |v i| ≤ 1 := by
    have hbound := Pivot.component hB hpr hr0 hr hlo ht ht1 he i
    rw [hhead,abs_of_pos hp] at hbound
    have hR : ∀ i, R i ≤ 1000 := by decide
    have hr' : val R i ≤ 1 := (div_le_one (by norm_num : (0:ℝ)<1000)).mpr (by exact_mod_cast hR i)
    dsimp only [v]
    rw [abs_div,abs_of_pos hp, div_le_one hp]
    exact hbound.trans (mul_le_of_le_one_left hp.le hr')
  have hx (i : I) : m 0 * v i = u i := mul_div_cancel₀ _ hp.ne'
  refine ⟨(v,t,(m 0)^2),?_,?_,?_⟩
  · exact ⟨⟨fun i => (abs_le.mp (hv i)).1,fun i => (abs_le.mp (hv i)).2⟩,
      ⟨fun i => (ht i).le, ht1⟩,sq_nonneg _,by change (m 0)^2 ≤ 7; nlinarith only [hp,hgap]⟩
  · refine ⟨?_,?_,by change v 0 = 1; dsimp only [v];rw [hhead,div_self hp.ne']⟩
    · intro i
      change (eisD i + applyRow (eisB l) t i) * v i =
        applyRow (eisA l) (fun j => t j * v j) i
      apply mul_left_cancel₀ hp.ne'
      rw [mul_left_comm, hx, he]
      unfold applyRow
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_left_comm (m 0),mul_left_comm (m 0),hx]
    · intro i
      change (t i)^2 * (1+(m 0)^2 * (v i)^2) = 1
      rw [← mul_pow,hx,hsq,← hm2]
      exact ht2 i
  · refine ⟨sq_pos_of_pos hp,c,s,hcs,hrot,?_⟩
    intro i
    change Real.sqrt ((m 0)^2) * v i = _
    rw [Real.sqrt_sq hp.le,hx,hre]

#print axioms real_lift
#print axioms base_only
#print axioms normalize
end
end Gap.Local
