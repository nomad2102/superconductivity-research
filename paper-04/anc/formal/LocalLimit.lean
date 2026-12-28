import LocalState
import OnsetChord
import Mathlib.Tactic.Abel

/- Compact localization and continuous first-order divided differences. -/
namespace Gap.Local
open scoped Matrix
open Finset Filter Topology
open Onset.Branch (G J pack unpack Coord pack_zero pack_injective pack_unpack
  G_zero_iff chord_action continuous_J)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 1150

lemma sys_iff (l : ℝ) (a : State) : system l a ↔ G l a = 0 := (G_zero_iff _ _ _ _).symm

lemma continuous_system : Continuous (fun p : ℝ × State => G p.1 p.2) := by
  unfold G
  apply Continuous.prod_mk
  · apply continuous_pi
    intro i
    apply Continuous.sub
    · apply Continuous.mul
      · refine continuous_const.add (continuous_finset_sum _ fun j _ => ?_)
        apply Continuous.mul
        · have lag (k : ℕ) : Continuous (fun p : ℝ × State => eisLag p.1 k) :=
            (continuous_const.mul continuous_fst).div_const _
          exact (lag _).sub (lag _)
        · exact (continuous_apply j).comp continuous_snd.snd.fst
      · exact (continuous_apply i).comp continuous_snd.fst
    · refine continuous_finset_sum _ fun j _ => ?_
      apply Continuous.mul
      · have lag (k : ℕ) : Continuous (fun p : ℝ × State => eisLag p.1 k) :=
          (continuous_const.mul continuous_fst).div_const _
        exact ((lag _).add (lag _)).sub continuous_const
      · exact ((continuous_apply j).comp continuous_snd.snd.fst).mul
          ((continuous_apply j).comp continuous_snd.fst)
  · apply Continuous.prod_mk
    · apply continuous_pi
      intro i
      have ht : Continuous fun p : ℝ × State => p.2.2.1 i :=
        (continuous_apply i).comp continuous_snd.snd.fst
      have hv : Continuous fun p : ℝ × State => p.2.1 i :=
        (continuous_apply i).comp continuous_snd.fst
      exact ((ht.pow 2).mul
        (continuous_const.add (continuous_snd.snd.snd.mul (hv.pow 2)))).sub continuous_const
    · exact ((continuous_apply 0).comp continuous_snd.fst).sub continuous_const

lemma compact_localize {X : Type} [TopologicalSpace X] [T2Space X] [Zero X]
    (G : ℝ → X → X) (box : Set X) (compact_box : IsCompact box)
    (continuous_system : Continuous (fun p : ℝ × X => G p.1 p.2))
    {r : ℝ} {b : X}
    (honly : ∀ a ∈ box, G r a = 0 → a = b)
    {S : Set (ℝ × X × X)} (hs : S ∈ 𝓝 (r,b,b)) :
    ∀ᶠ l in 𝓝 r, 0 ≤ l → l ≤ 2 → ∀ a ∈ box, G l a = 0 → ∀ a' ∈ box, G l a' = 0 →
      (l,a,a') ∈ S := by
  obtain ⟨U,hu,ho,hr⟩ := mem_nhds_iff.mp hs
  let T : Set (ℝ × X × X) :=
    ((Set.Icc 0 2 ×ˢ (box ×ˢ box)) ∩ {p | G p.1 p.2.1 = 0} ∩
      {p | G p.1 p.2.2 = 0}) ∩ Uᶜ
  have c1 : Continuous (fun p : ℝ × X × X => G p.1 p.2.1) :=
    continuous_system.comp (continuous_fst.prod_mk continuous_snd.fst)
  have c2 : Continuous (fun p : ℝ × X × X => G p.1 p.2.2) :=
    continuous_system.comp (continuous_fst.prod_mk continuous_snd.snd)
  have hc : IsCompact T :=
    (((isCompact_Icc.prod (compact_box.prod compact_box)).inter_right
      (isClosed_eq c1 continuous_const)).inter_right
        (isClosed_eq c2 continuous_const)).inter_right ho.isClosed_compl
  have hcl := (hc.image continuous_fst).isClosed
  have hh : r ∈ (Prod.fst '' T)ᶜ := by
    rintro ⟨⟨l,a,a'⟩,⟨⟨⟨⟨_,ha,ha'⟩,he⟩,he'⟩,hne⟩,eq⟩
    change l = r at eq
    subst l
    have h1 := honly a ha he
    have h2 := honly a' ha' he'
    subst a
    subst a'
    exact hne hr
  filter_upwards [hcl.isOpen_compl.mem_nhds hh] with l hl
  intro h0 h2 a ha he a' ha' he'
  apply hu
  by_contra hne
  exact hl ⟨(l,a,a'),⟨⟨⟨⟨⟨h0,h2⟩,ha,ha'⟩,he⟩,he'⟩,hne⟩,rfl⟩

lemma localize {r : ℝ} {b : State}
    (honly : ∀ a ∈ box, G r a = 0 → a = b)
    {S : Set (ℝ × State × State)} (hs : S ∈ 𝓝 (r,b,b)) :
    ∀ᶠ l in 𝓝 r, 0 ≤ l → l ≤ 2 → ∀ a ∈ box, G l a = 0 → ∀ a' ∈ box, G l a' = 0 →
      (l,a,a') ∈ S := by
  exact compact_localize G box compact_box continuous_system honly hs

lemma g_mix (l r : ℝ) (b : State) :
    G l b - G r b = (l-r) • (G 1 b - G 0 b) := by
  have hab (x : ℝ) : G x b = (1-x) • G 0 b + x • G 1 b := by
    have hx : Window.mix x 0 1 = x := by unfold Window.mix;ring
    apply Prod.ext
    · funext i
      change (eisD i + applyRow (eisB x) b.2.1 i) * b.1 i -
        applyRow (eisA x) (fun j => b.2.1 j * b.1 j) i = _
      have ha (i j : Fin 8) : eisA x i j = Window.mix x (eisA 0 i j) (eisA 1 i j) := by
        rw [← Window.lineA,hx]
      have hb (i j : Fin 8) : eisB x i j = Window.mix x (eisB 0 i j) (eisB 1 i j) := by
        rw [← Window.lineB,hx]
      change _ = (1-x) * (G 0 b).1 i + x * (G 1 b).1 i
      simp only [G,applyRow]
      simp_rw [ha,hb,Window.mix_mul,Window.mix_sum,Window.const_add_mix,
        Window.mix_mul,Window.mix_sub]
      rfl
    · apply Prod.ext
      · funext i
        change _ = (1-x) * (G 0 b).2.1 i + x * (G 1 b).2.1 i
        simp only [G]
        ring
      · change _ = (1-x) * (G 0 b).2.2 + x * (G 1 b).2.2
        simp only [G]
        ring
  rw [hab l,hab r]
  simp only [sub_smul,smul_sub,one_smul]
  abel

def transform {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (y : ι → ℝ) : ι → ℝ :=
  fun i => (M.adjugate *ᵥ y) i / M.det

def evaluate {X Y ι : Type} [Fintype ι] [DecidableEq ι]
    (M : X → Matrix ι ι ℝ) (y : ι → ℝ) (f : (ι → ℝ) → Y) (p : X) : Y :=
  f (transform (M p) y)

def chord (b : State) (p : ℝ × State × State) := J p.1 p.2.1 b
def secant (b : State) := evaluate (chord b) (pack (G 0 b - G 1 b)) unpack

lemma inv_act_cont {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype ι] [DecidableEq ι]
    (M : X → Matrix ι ι ℝ) (y : ι → ℝ) (x : X)
    (hc : Continuous M) (N : Matrix ι ι ℝ) (h : N.det ≠ 0) (he : M x = N) :
    ∀ f : (ι → ℝ) → Y, Continuous f → ContinuousAt (evaluate M y f) x := by
  subst N
  intro f hf
  change ContinuousAt (f ∘ fun p => transform (M p) y) x
  apply hf.continuousAt.comp
  have cf := hc.matrix_adjugate.matrix_mulVec (continuous_const (y := y))
  apply continuousAt_pi.mpr
  intro i
  exact ((continuous_apply i).comp cf).continuousAt.div hc.matrix_det.continuousAt h

lemma nonsing_near {X ι : Type} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    (M : X → Matrix ι ι ℝ) (x : X)
    (hc : Continuous M) (N : Matrix ι ι ℝ) (h : N.det ≠ 0) (he : M x = N) :
    ∀ᶠ p in 𝓝 x, (M p).det ≠ 0 := by
  subst N
  exact (hc.matrix_det.continuousAt (x := x)).eventually_ne h

lemma inv_act {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (u v : ι → ℝ) (s : ℝ) (hM : M.det ≠ 0) (hc : M *ᵥ u = s • v) :
    u = s • transform M v := by
  have ht := congrArg (fun w : ι → ℝ => M.adjugate *ᵥ w) hc
  change M.adjugate *ᵥ (M *ᵥ u) = M.adjugate *ᵥ (s • v) at ht
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec,Matrix.mulVec_smul] at ht
  funext i
  have hi := congrFun ht i
  simp only [transform,Pi.smul_apply,smul_eq_mul] at hi ⊢
  rw [← mul_div_assoc,eq_div_iff hM,mul_comm]
  exact hi

lemma cont_unpack : Continuous unpack := by
  exact (continuous_pi (fun i => continuous_apply (some (.inl i)))).prod_mk
    ((continuous_pi (fun i => continuous_apply (some (.inr i)))).prod_mk (continuous_apply none))

lemma cont_secant {b : State} {r : ℝ} (h : (J r b b).det ≠ 0) :
    ContinuousAt (secant b) (r,b,b) := by
  have cM : Continuous (fun p : ℝ × State × State => J p.1 p.2.1 b) :=
    continuous_J.comp (continuous_fst.prod_mk (continuous_snd.fst.prod_mk continuous_const))
  exact inv_act_cont (chord b) (pack (G 0 b - G 1 b)) (r,b,b) cM (J r b b) h rfl unpack cont_unpack

lemma solve_packed {X : Type} (F : X → Matrix Coord Coord ℝ)
    (p : X) (M : Matrix Coord Coord ℝ) (hd : M.det ≠ 0) (he : F p = M)
    (u : State) (v : Coord → ℝ) (s : ℝ) (h : M *ᵥ pack u = s • v) :
    u = s • evaluate F v unpack p := by
  have hs (x : ℝ) (w : State) : pack (x • w) = x • pack w := by
    funext i; rcases i with _ | (i|i) <;> rfl
  apply pack_injective
  rw [hs,evaluate,pack_unpack,he]
  exact inv_act M (pack u) v s hd h

lemma secant_eq {b a : State} {r l : ℝ} (hb : G r b = 0) (ha : G l a = 0)
    (hM : (J l a b).det ≠ 0) : a = b + (l-r) • secant b (l,a,a) := by
  have he : G l a - G l b = (l-r) • (G 0 b - G 1 b) := by
    have hm := g_mix l r b
    rw [hb,sub_zero] at hm
    rw [ha,zero_sub,hm,← smul_neg,neg_sub]
  have hs (x : ℝ) (v : State) : pack (x • v) = x • pack v := by
    funext i;rcases i with _ | (i|i) <;> rfl
  have hc := chord_action l a b
  rw [he,hs] at hc
  rw [add_comm,← sub_eq_iff_eq_add]
  exact solve_packed (chord b) (l,a,a) (J l a b) hM rfl
    (a-b) (pack (G 0 b - G 1 b)) (l-r) hc

#print axioms inv_act
#print axioms cont_secant
#print axioms localize
#print axioms secant_eq
end
end Gap.Local
