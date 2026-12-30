import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Two-band comparison for incomplete spectra

The energy parameter is z = E/(2 k_B T). Lags can be signed since the
transfer is even. We compare real quadratic forms on arbitrary finite sets
of frequencies, using the Rayleigh formulation of the spectral bound.
-/

namespace PaperFive
open Finset Real Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

def symbol (z s : ℝ) : ℝ := z / sinh z * cosh (z*s)

def lag (k : ℤ) (s : ℝ) : ℝ := cos ((k : ℝ) * π * (1-s))

def transfer (z : ℝ) (k : ℤ) : ℝ := z^2 / (z^2 + ((k : ℝ) * π)^2)

def primitive (z t s : ℝ) : ℝ :=
  z / sinh z * ((z * sinh (z*s) * cos (t*(1-s)) -
    t * cosh (z*s) * sin (t*(1-s))) / (z^2 + t^2))

theorem symbol_pos {z : ℝ} (hz : 0 < z) (s : ℝ) : 0 < symbol z s :=
  mul_pos (div_pos hz (sinh_pos_iff.mpr hz)) (cosh_pos _)

theorem symbol_floor {z : ℝ} (hz : 0 < z) (s : ℝ) : symbol z 0 ≤ symbol z s := by
  simp only [symbol, mul_zero, cosh_zero]
  exact mul_le_mul_of_nonneg_left (one_le_cosh _) (div_pos hz (sinh_pos_iff.mpr hz)).le

theorem primitive_deriv {z : ℝ} (hz : 0 < z) (t s : ℝ) :
    HasDerivAt (primitive z t) (symbol z s * cos (t*(1-s))) s := by
  have a := (hasDerivAt_id' s).const_mul z
  have b := ((hasDerivAt_id' s).const_sub 1).const_mul t
  have aux := (((((a.sinh.const_mul z).mul b.cos).sub
    ((a.cosh.const_mul t).mul b.sin)).div_const (z^2+t^2))).const_mul (z / sinh z)
  convert aux using 1
  unfold symbol
  field_simp
  ring

theorem symbol_continuous (z : ℝ) : Continuous (symbol z) := by
  unfold symbol
  have h : Continuous (fun s : ℝ => z*s) := continuous_const.mul continuous_id'
  exact continuous_const.mul (Real.continuous_cosh.comp h)

theorem lag_continuous (k : ℤ) : Continuous (lag k) :=
  Real.continuous_cos.comp (show Continuous (fun s : ℝ => (k : ℝ)*π*(1-s)) from
    continuous_const.mul (continuous_const.sub continuous_id'))

theorem fourier {z : ℝ} (hz : 0 < z) (k : ℤ) :
    (∫ s in (0 : ℝ)..1, symbol z s * lag k s) = transfer z k := by
  unfold lag
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := primitive z ((k : ℝ) * π)) (fun s _ => primitive_deriv hz _ s)
    (((symbol_continuous z).mul (lag_continuous k)).intervalIntegrable 0 1)]
  simp only [primitive, transfer, sub_self, mul_zero, mul_one, sinh_zero, sin_zero, cos_zero,
    sub_zero, sin_int_mul_pi, zero_mul, zero_div]
  field_simp
  ring

def oddFreq (n : ℕ) : ℝ := 2*(n : ℝ)+1

theorem oddFreq_pos (n : ℕ) : 0 < oddFreq n := by unfold oddFreq; positivity

def mode (n : ℕ) (s : ℝ) : ℝ :=
  cos (((n : ℝ) + 1/2) * π * (1-s)) / √(oddFreq n)

theorem mode_continuous (n : ℕ) : Continuous (mode n) :=
  (Real.continuous_cos.comp (show Continuous (fun s : ℝ => ((n : ℝ)+1/2)*π*(1-s)) from
    continuous_const.mul (continuous_const.sub continuous_id'))).div_const _

def folded (c : ℤ → ℝ) (n m : ℕ) : ℝ :=
  (c ((n : ℤ)-m) + c ((n : ℤ)+m+1)) / √(oddFreq n * oddFreq m)

theorem mode_product (n m : ℕ) (s : ℝ) :
    2 * mode n s * mode m s = folded (fun k => lag k s) n m := by
  unfold mode folded lag
  rw [sqrt_mul (oddFreq_pos n).le, cos_add_cos]
  push_cast
  have hn := sqrt_pos.2 (oddFreq_pos n)
  have hm := sqrt_pos.2 (oddFreq_pos m)
  rw [show ((((n : ℝ)-m)*π*(1-s)+((n : ℝ)+m+1)*π*(1-s))/2) =
      ((n : ℝ)+1/2)*π*(1-s) by ring,
    show ((((n : ℝ)-m)*π*(1-s)-((n : ℝ)+m+1)*π*(1-s))/2) =
      -(((m : ℝ)+1/2)*π*(1-s)) by ring, cos_neg]
  field_simp

theorem gram {z : ℝ} (hz : 0 < z) (n m : ℕ) :
    (∫ s in (0 : ℝ)..1, symbol z s * (2 * mode n s * mode m s)) =
      folded (transfer z) n m := by
  simp_rw [mode_product, folded, ← mul_div_assoc, mul_add]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (((symbol_continuous _).mul
      (lag_continuous _)).intervalIntegrable 0 1) (((symbol_continuous _).mul
      (lag_continuous _)).intervalIntegrable 0 1), fourier hz, fourier hz]

/-- Constant symbol 1 gives exactly the normalizing diagonal. -/
theorem lag_mean (k : ℤ) :
    (∫ s in (0 : ℝ)..1, lag k s) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst k
    simp [lag]
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ => sin ((k : ℝ)*π*(1-x)) / (-((k : ℝ)*π)))
      (lag k s) s := by
    convert ((((hasDerivAt_id' s).const_sub 1).const_mul ((k : ℝ)*π)).sin.div_const
      (-((k : ℝ)*π))) using 1
    unfold lag
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((lag_continuous k).intervalIntegrable 0 1)]
  simp [sin_int_mul_pi]

theorem orthogonal (n m : ℕ) :
    (∫ s in (0 : ℝ)..1, 2 * mode n s * mode m s) =
      if n = m then 1 / oddFreq n else 0 := by
  simp_rw [mode_product, folded]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add ((lag_continuous _).intervalIntegrable 0 1)
      ((lag_continuous _).intervalIntegrable 0 1), lag_mean, lag_mean]
  rw [if_neg (show (n : ℤ)+m+1 ≠ 0 by omega)]
  by_cases h : n = m
  · subst m
    simp [← sq, sqrt_sq (oddFreq_pos n).le]
  · simp [h, show (n : ℤ)-m ≠ 0 by omega]

section Allocation
variable {B : Type} [Fintype B]

def feasible (cap : B → ℝ) (X : ℝ) : Set (B → ℝ) :=
  Set.Icc 0 cap ∩ {x | ∑ i, x i = X}

def cost (z x : B → ℝ) (s : ℝ) : ℝ := ∑ i, x i * symbol (z i) s

theorem cost_continuous (z x : B → ℝ) : Continuous (cost z x) :=
  continuous_finset_sum _ fun i _ => continuous_const.mul (symbol_continuous (z i))

variable {cap : B → ℝ} {X : ℝ}

theorem minimum_exists (hf : (feasible cap X).Nonempty) (z : B → ℝ) (s : ℝ) :
    ∃ x ∈ feasible cap X, ∀ y ∈ feasible cap X, cost z x s ≤ cost z y s := by
  have hc : IsCompact (feasible cap X) :=
    isCompact_Icc.inter_right (isClosed_eq
      (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const)
  exact hc.exists_isMinOn hf (f := fun x => cost z x s)
    (continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)).continuousOn

def pick (hf : (feasible cap X).Nonempty) (z : B → ℝ) (s : ℝ) : B → ℝ :=
  (minimum_exists hf z s).choose

def envelope (hf : (feasible cap X).Nonempty) (z : B → ℝ) (s : ℝ) : ℝ :=
  cost z (pick hf z s) s

theorem pick_mem (hf : (feasible cap X).Nonempty) (z : B → ℝ) (s : ℝ) :
    pick hf z s ∈ feasible cap X := (minimum_exists hf z s).choose_spec.1

theorem envelope_le (hf : (feasible cap X).Nonempty) (z : B → ℝ) (s : ℝ)
    {x : B → ℝ} (hx : x ∈ feasible cap X) : envelope hf z s ≤ cost z x s :=
  (minimum_exists hf z s).choose_spec.2 x hx

/-- Greedy certificate. Costs tied with the last filled bin are unrestricted. -/
theorem greedy (hf : (feasible cap X).Nonempty) (z : B → ℝ) (s t : ℝ)
    {x : B → ℝ} (hx : x ∈ feasible cap X)
    (below : ∀ i, symbol (z i) s < t → x i = cap i)
    (above : ∀ i, t < symbol (z i) s → x i = 0) :
    envelope hf z s = cost z x s := by
  apply le_antisymm (envelope_le hf z s hx)
  let y := pick hf z s
  have hy := pick_mem hf z s
  have step : ∑ i, (x i - y i) * (symbol (z i) s - t) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rcases lt_trichotomy (symbol (z i) s) t with h|h|h
    · rw [below i h]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hy.1.2 i)) (sub_nonpos.mpr h.le)
    · rw [h, sub_self, mul_zero]
    · rw [above i h]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hy.1.1 i)) (sub_nonneg.mpr h.le)
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul] at step
  have hx' : ∑ i, x i = X := hx.2
  have hy' : ∑ i, y i = X := hy.2
  rw [hx', hy', sub_self, sub_zero] at step
  exact sub_nonpos.mp step

/-- The minimizing allocation may jump, but its value is continuous. -/
theorem envelope_continuous (hf : (feasible cap X).Nonempty) (z : B → ℝ) :
    Continuous (envelope hf z) := by
  let err (s t : ℝ) := ∑ i, cap i * |symbol (z i) s - symbol (z i) t|
  have bound (s t : ℝ) : envelope hf z s - envelope hf z t ≤ err s t := by
    apply le_trans (sub_le_sub_right (envelope_le hf z s (pick_mem hf z t)) _)
    change cost z (pick hf z t) s - cost z (pick hf z t) t ≤ _
    dsimp only [cost, err]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub]
    have h := (pick_mem hf z t).1
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (show 0 ≤ pick hf z t i from h.1 i)
      |>.trans (mul_le_mul_of_nonneg_right (h.2 i) (abs_nonneg _))
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun s => err s t) :=
    continuous_finset_sum _ fun i _ =>
      continuous_const.mul (((symbol_continuous _).sub continuous_const).abs)
  have h0 : err t t = 0 := by simp [err]
  apply squeeze_zero (fun s => dist_nonneg) _ (h0 ▸ hc.tendsto t : Tendsto (fun s => err s t) (𝓝 t) (𝓝 0))
  intro s
  rw [Real.dist_eq, abs_le]
  constructor
  · have h := bound t s
    rw [show err t s = err s t from sum_congr rfl (fun _ _ => by rw [abs_sub_comm])] at h
    linarith
  · exact bound s t

theorem envelope_bounds (hf : (feasible cap X).Nonempty) {z x : B → ℝ}
    (hz : ∀ i, 0 < z i) (hx : x ∈ feasible cap X) (s : ℝ) :
    0 ≤ envelope hf z 0 ∧ envelope hf z 0 ≤ envelope hf z s ∧
      envelope hf z s ≤ cost z x s := by
  refine ⟨?_, ?_, envelope_le hf z s hx⟩
  · exact Finset.sum_nonneg fun i _ => mul_nonneg ((pick_mem hf z 0).1.1 i)
      (symbol_pos (hz i) _).le
  · refine (envelope_le hf z 0 (pick_mem hf z s)).trans ?_
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (symbol_floor (hz i) s) ((pick_mem hf z s).1.1 i)

end Allocation

section Forms

/-- Unnormalized normal modes. Squaring leaves a global factor two. -/
def wave (F : Finset ℕ) (u : ℕ → ℝ) (s : ℝ) : ℝ := ∑ n ∈ F, u n * mode n s

def penalty (F : Finset ℕ) (h : ℝ → ℝ) (u : ℕ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, h s * (2 * (wave F u s)^2)

def quad (F : Finset ℕ) (K : ℕ → ℕ → ℝ) (u : ℕ → ℝ) : ℝ :=
  ∑ n ∈ F, ∑ m ∈ F, u n * u m * K n m

variable (F : Finset ℕ)

theorem wave_continuous (u : ℕ → ℝ) : Continuous (wave F u) :=
  continuous_finset_sum _ fun i _ => continuous_const.mul (mode_continuous i)

theorem penalty_mono {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, g s ≤ h s) (u : ℕ → ℝ) :
    penalty F g u ≤ penalty F h u := by
  have hw := (continuous_const (y := (2 : ℝ))).mul ((wave_continuous F u).pow 2)
  exact intervalIntegral.integral_mono_on zero_le_one
    ((hg.mul hw).intervalIntegrable 0 1) ((hh.mul hw).intervalIntegrable 0 1)
      (fun s hs => mul_le_mul_of_nonneg_right (hle s hs) (by positivity))

theorem penalty_expand {h : ℝ → ℝ} (hh : Continuous h) (u : ℕ → ℝ) :
    penalty F h u = quad F (fun n m =>
      ∫ s in (0 : ℝ)..1, h s * (2 * mode n s * mode m s)) u := by
  let f (n m : ℕ) (s : ℝ) := u n * u m * (h s * (2 * mode n s * mode m s))
  have hf (n m : ℕ) : Continuous (f n m) :=
    continuous_const.mul (hh.mul
      ((continuous_const.mul (mode_continuous n)).mul (mode_continuous m)))
  have eqn (s : ℝ) : h s * (2 * (wave F u s)^2) = ∑ n ∈ F, ∑ m ∈ F, f n m s := by
    dsimp only [wave, f]
    rw [sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  unfold penalty quad
  simp_rw [eqn]
  rw [intervalIntegral.integral_finset_sum (f := fun n s => ∑ m ∈ F, f n m s)
    (fun n _ => (continuous_finset_sum _ (fun m _ => hf n m)).intervalIntegrable 0 1)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_finset_sum (f := f n)
    (fun m _ => (hf n m).intervalIntegrable 0 1)]
  exact Finset.sum_congr rfl fun m _ => intervalIntegral.integral_const_mul _ _

theorem penalty_line {z : ℝ} (hz : 0 < z) (u : ℕ → ℝ) :
    penalty F (symbol z) u = quad F (folded (transfer z)) u := by
  rw [penalty_expand F (symbol_continuous z)]
  simp_rw [gram hz]

theorem penalty_scalar (c : ℝ) (u : ℕ → ℝ) :
    penalty F (fun _ => c) u = c * ∑ n ∈ F, (u n)^2 / oddFreq n := by
  rw [penalty_expand F continuous_const]
  unfold quad
  simp_rw [intervalIntegral.integral_const_mul, orthogonal]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_eq_single_of_mem n hn]
  · rw [if_pos rfl]
    ring
  · intro m _ hmn
    simp [Ne.symm hmn]

variable {B : Type} [Fintype B] {cap z x : B → ℝ} {X : ℝ}

theorem penalty_lines (hz : ∀ i, 0 < z i) (x : B → ℝ) (u : ℕ → ℝ) :
    penalty F (cost z x) u = ∑ i, x i * quad F (folded (transfer (z i))) u := by
  let f (i : B) (s : ℝ) := x i * (symbol (z i) s * (2 * (wave F u s)^2))
  have hc (i : B) : Continuous (f i) :=
    continuous_const.mul ((symbol_continuous _).mul
      (continuous_const.mul ((wave_continuous _ _).pow 2)))
  unfold penalty cost
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finset_sum (f := f)
    (fun i _ => (hc i).intervalIntegrable 0 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [f]
  rw [intervalIntegral.integral_const_mul, ← penalty_line F (hz i)]
  rfl

/-- Expansion of the removed intraband and restored interband terms,
at one frequency pair in the symmetrized coordinates. -/
theorem block_identity (a d x r l h u v p q : ℝ) (hr : 0 ≤ r) :
    u*p*((a-x)*l-a*h) + v*q*((d-r*x)*l-d*h) + (u*q+v*p)*√r*x*l =
      u*p*a*(l-h) + v*q*d*(l-h) - x*(u-√r*v)*(p-√r*q)*l := by
  have h := congrArg (fun a => x*v*q*l*a) (Real.sq_sqrt hr)
  dsimp only at h
  linarith

/-- Only the q-direction u-√r v is penalized. The base is independent of
the allocation and may already include the full normal subtraction. -/
theorem interband (hf : (feasible cap X).Nonempty) (hz : ∀ i, 0 < z i)
    (hx : x ∈ feasible cap X) (base r : ℝ) (u v : ℕ → ℝ) :
    let w := fun n => u n - √r * v n
    let U := base - penalty F (envelope hf z) w
    let S := base - envelope hf z 0 * ∑ n ∈ F, (w n)^2 / oddFreq n
    base - (∑ i, x i * quad F (folded (transfer (z i))) w) ≤ U ∧
    U ≤ S ∧ S ≤ base := by
  dsimp only
  rw [← penalty_lines F hz, ← penalty_scalar F]
  refine ⟨sub_le_sub_left (penalty_mono F (envelope_continuous hf z)
      (cost_continuous z x) (fun s _ => (envelope_bounds hf hz hx s).2.2) _) _,
    sub_le_sub_left (penalty_mono F continuous_const (envelope_continuous hf z)
      (fun s _ => (envelope_bounds hf hz hx s).2.1) _) _, ?_⟩
  rw [penalty_scalar]
  exact sub_le_self _ (mul_nonneg (envelope_bounds hf hz hx 0).1
    (Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (oddFreq_pos n).le))

/-- Rayleigh formulation. T may be the unit sphere in the two-band space.
The hypotheses identify the four separate least upper bounds. -/
theorem spectral_chain {T : Type} (base : T → ℝ) (r : ℝ) (u v : T → ℕ → ℝ)
    (hf : (feasible cap X).Nonempty) (hz : ∀ i, 0 < z i)
    (V U S D : ℝ)
    (hV : IsLUB (Set.range (fun p : T × (feasible cap X) =>
      base p.1 - ∑ i, p.2.val i * quad F (folded (transfer (z i)))
        (fun n => u p.1 n - √r * v p.1 n))) V)
    (hU : IsLUB (Set.range (fun t => base t -
      penalty F (envelope hf z) (fun n => u t n - √r * v t n))) U)
    (hS : IsLUB (Set.range (fun t => base t -
      envelope hf z 0 * ∑ n ∈ F, (u t n - √r * v t n)^2 / oddFreq n)) S)
    (hD : IsLUB (Set.range base) D) :
    V ≤ U ∧ U ≤ S ∧ S ≤ D := by
  refine ⟨hV.2 ?_, hU.2 ?_, hS.2 ?_⟩
  · rintro _ ⟨⟨t,x⟩,rfl⟩
    exact (interband F hf hz x.property (base t) r (u t) (v t)).1.trans (hU.1 ⟨t,rfl⟩)
  · rintro _ ⟨t,rfl⟩
    exact (interband F hf hz (pick_mem hf z 0) (base t) r (u t) (v t)).2.1.trans (hS.1 ⟨t,rfl⟩)
  · rintro _ ⟨t,rfl⟩
    exact (interband F hf hz (pick_mem hf z 0) (base t) r (u t) (v t)).2.2.trans (hD.1 ⟨t,rfl⟩)

end Forms

namespace Tail

def ceiling (U a b d : ℝ) : ℝ := (U+d+√((U-d)^2+4*a*b))/2

/-- Two-block comparison in squared norms X, Y, allowing zero couplings. -/
theorem combine {U a b d X Y L M P : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (head : L ≤ U*X) (tail : M ≤ d*Y) (cross : P^2 ≤ a*X*(b*Y)) :
    L + 2*P + M ≤ ceiling U a b d * (X+Y) := by
  let R := ceiling U a b d
  have hq : 0 ≤ (U-d)^2 + 4*a*b := by positivity
  have hs := Real.sq_sqrt hq
  have h0 := Real.sqrt_nonneg ((U-d)^2 + 4*a*b)
  have h1 : U-d ≤ √((U-d)^2+4*a*b) := by nlinarith [mul_nonneg ha hb]
  have h2 : d-U ≤ √((U-d)^2+4*a*b) := by nlinarith [mul_nonneg ha hb]
  have hu : 0 ≤ R-U := by dsimp only [R, ceiling]; linarith
  have hd : 0 ≤ R-d := by dsimp only [R, ceiling]; linarith
  have hprod : (R-U)*(R-d) = a*b := by dsimp only [R, ceiling]; linarith
  have hp : P^2 ≤ ((R-U)*X)*((R-d)*Y) := by
    apply cross.trans
    rw [mul_mul_mul_comm (R-U), hprod]
    exact le_of_eq (mul_mul_mul_comm a X b Y)
  have hsum : 0 ≤ (R-U)*X + (R-d)*Y := add_nonneg (mul_nonneg hu hx) (mul_nonneg hd hy)
  have hmain : 2*P ≤ (R-U)*X + (R-d)*Y := by
    nlinarith [sq_nonneg ((R-U)*X - (R-d)*Y)]
  change _ ≤ R * _
  linarith

section Schur
variable {I J : Type} [Fintype I] [Fintype J]

def energy (x : I → ℝ) : ℝ := ∑ i, (x i)^2

def pairing (K : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) : ℝ :=
  ∑ i, ∑ j, K i j * x i * y j

def row (K : I → J → ℝ) (w : I → ℝ) (z : J → ℝ) (i : I) : ℝ :=
  ∑ j, K i j * z j / w i

theorem energy_nonneg (x : I → ℝ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weighted_pair {w z : ℝ} (hw : 0 < w) (hz : 0 < z) (x y : ℝ) :
    2*x*y ≤ z/w*x^2 + w/z*y^2 := by
  field_simp
  rw [le_div_iff₀ (mul_pos hw hz)]
  nlinarith [sq_nonneg (z*x-w*y)]

/-- Weighted Schur bound with a signed diagonal. -/
theorem schur {K : I → I → ℝ} {w : I → ℝ} {d : ℝ}
    (symm : ∀ i j, K i j = K j i) (off : ∀ i j, i ≠ j → 0 ≤ K i j)
    (hw : ∀ i, 0 < w i) (rows : ∀ i, row K w w i ≤ d) (x : I → ℝ) :
    pairing K x x ≤ d * energy x := by
  let t (i j : I) := K i j * w j / w i * (x i)^2
  have bound (i j : I) : 2 * (K i j * x i * x j) ≤ t i j + t j i := by
    dsimp only [t]
    by_cases e : i = j
    · subst j
      have h := hw i
      field_simp
      exact le_of_eq (by ring)
    · rw [← symm i j]
      have h := mul_le_mul_of_nonneg_left (weighted_pair (hw i) (hw j) (x i) (x j)) (off i j e)
      rw [mul_div_assoc (K i j) (w j) (w i), mul_div_assoc (K i j) (w i) (w j)]
      linarith only [h]
  have total : 2 * pairing K x x ≤ (∑ i, ∑ j, t i j) + ∑ j, ∑ i, t i j := by
    unfold pairing
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => bound i j
  have swap : (∑ j, ∑ i, t i j) = ∑ i, ∑ j, t i j := Finset.sum_comm
  have hu : (∑ i, ∑ j, t i j) ≤ d * energy x := by
    dsimp only [energy, t]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (rows i) (sq_nonneg _)
  linarith

theorem discriminant {P A D : ℝ} (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 2*t*P ≤ t^2*A + D) : P^2 ≤ A*D := by
  rcases hA.eq_or_lt with ha|ha
  · rw [← ha, zero_mul]
    by_cases hp : P = 0
    · simp [hp]
    · have m := h ((D+1)/(2*P))
      rw [← ha, mul_zero, zero_add] at m
      have hh : 2*((D+1)/(2*P))*P = D+1 := by field_simp; ring
      linarith
  · have m := h (P/A)
    have hm := mul_le_mul_of_nonneg_right m ha.le
    rw [show 2*(P/A)*P*A = 2*P^2 by field_simp; ring,
        show ((P/A)^2*A+D)*A = P^2+D*A by field_simp; ring] at hm
    linarith

theorem rectangular {K : I → J → ℝ} {w : I → ℝ} {z : J → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hk : ∀ i j, 0 ≤ K i j) (hw : ∀ i, 0 < w i) (hz : ∀ j, 0 < z j)
    (front : ∀ i, row K w z i ≤ a) (back : ∀ j, row (fun j i => K i j) z w j ≤ b)
    (x : I → ℝ) (y : J → ℝ) : (pairing K x y)^2 ≤ a * energy x * (b * energy y) := by
  apply discriminant (mul_nonneg ha (energy_nonneg x))
  intro t
  let l (i : I) (j : J) := K i j * z j / w i * ((t^2)*(x i)^2)
  let r (i : I) (j : J) := K i j * w i / z j * (y j)^2
  have point (i : I) (j : J) :
      2*t*(K i j * x i * y j) ≤ l i j + r i j := by
    have h := mul_le_mul_of_nonneg_left (weighted_pair (hw i) (hz j) (t*x i) (y j)) (hk i j)
    dsimp only [l, r]
    rw [mul_div_assoc (K i j) (z j) (w i), mul_div_assoc (K i j) (w i) (z j)]
    linarith only [h]
  have left : (∑ i, ∑ j, l i j) ≤ t^2 * (a * energy x) := by
    dsimp only [energy, l]
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul, mul_left_comm (t^2)]
    exact mul_le_mul_of_nonneg_right (front i) (by positivity)
  have right : (∑ i, ∑ j, r i j) ≤ b * energy y := by
    dsimp only [energy, r]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (back j) (sq_nonneg _)
  apply le_trans _ (add_le_add left right)
  unfold pairing
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => point i j

theorem finite_support {K : I → I → ℝ} {B : I → J → ℝ} {T : J → J → ℝ}
    {w : I → ℝ} {z : J → ℝ} {U a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : ∀ i, 0 < w i) (hz : ∀ j, 0 < z j)
    (head : ∀ x, pairing K x x ≤ U * energy x)
    (symm : ∀ i j, T i j = T j i) (off : ∀ i j, i ≠ j → 0 ≤ T i j)
    (tail : ∀ i, row T z z i ≤ d)
    (hk : ∀ i j, 0 ≤ B i j)
    (front : ∀ i, row B w z i ≤ a) (back : ∀ j, row (fun j i => B i j) z w j ≤ b)
    (x : I → ℝ) (y : J → ℝ) :
    pairing K x x + 2*pairing B x y + pairing T y y ≤
      ceiling U a b d * (energy x + energy y) :=
  combine ha hb (energy_nonneg x) (energy_nonneg y) (head x)
    (schur symm off hz tail y) (rectangular ha hk hw hz front back x y)

end Schur

/-- Consecutive positive lags, starting with k. -/
def window (R : ℕ → ℝ) (k L : ℕ) : ℝ := ∑ j ∈ Finset.range L, R (k+j)

def S (k : ℕ) : ℝ := 1 / (k : ℝ)^2 + 1 / (k : ℝ)

section Rows
variable {R : ℕ → ℝ} {C : ℝ}

theorem window_split (R : ℕ → ℝ) (k L M : ℕ) :
    window R k (L+M) = window R k L + window R (k+L) M := by
  unfold window
  rw [Finset.sum_range_add]
  simp_rw [Nat.add_assoc]

theorem next_lag (hc : 0 ≤ C) (decay : ∀ k : ℕ, 0 < k → R k ≤ C / (k : ℝ)^2)
    {k : ℕ} (hk : 0 < k) :
    R (k+1) ≤ C / (k : ℝ) - C / ((k : ℝ)+1) := by
  apply (decay _ (Nat.succ_pos k)).trans
  push_cast
  have h : (0 : ℝ) < k := by exact_mod_cast hk
  calc
    _ ≤ C / ((k : ℝ)*((k : ℝ)+1)) := by
      apply div_le_div_of_nonneg_left hc (by positivity)
      nlinarith
    _ = _ := by field_simp; ring

theorem after_lag (hc : 0 ≤ C) (decay : ∀ k : ℕ, 0 < k → R k ≤ C / (k : ℝ)^2)
    {k : ℕ} (hk : 0 < k) (L : ℕ) :
    window R (k+1) L ≤ C / (k : ℝ) := by
  have h (M : ℕ) :
      window R (k+1) M ≤ C / (k : ℝ) - C / ((k : ℝ)+(M : ℝ)) := by
    induction M with
    | zero => simp [window]
    | succ M ih =>
      have h1 := next_lag hc decay (show 0 < k+M by omega)
      unfold window at ih ⊢
      rw [Finset.sum_range_succ, show k+1+M = k+M+1 by omega]
      push_cast at h1 ⊢
      rw [← add_assoc]
      linarith
  exact (h L).trans (sub_le_self _ (by positivity))

theorem from_lag (hc : 0 ≤ C) (decay : ∀ k : ℕ, 0 < k → R k ≤ C / (k : ℝ)^2)
    {k : ℕ} (hk : 0 < k) (L : ℕ) :
    window R k L ≤ C * S k := by
  cases L with
  | zero => simp only [window, Finset.range_zero, Finset.sum_empty, S]; positivity
  | succ L =>
    rw [Nat.add_comm L 1, window_split,
      show window R k 1 = R k by simp [window]]
    unfold S
    have h := add_le_add (decay k hk) (after_lag hc decay hk L)
    simpa only [mul_add, mul_one_div] using h

theorem front_row (hc : 0 ≤ C) (decay : ∀ k : ℕ, 0 < k → R k ≤ C / (k : ℝ)^2)
    {n N : ℕ} (hn : n < N) (L : ℕ) :
    (window R (N-n) L + window R (N+n+1) L) / oddFreq n ≤
      C * (S (N-n) + S (N+n+1)) / oddFreq n := by
  apply div_le_div_of_nonneg_right _ (oddFreq_pos _).le
  rw [mul_add]
  exact add_le_add (from_lag hc decay (by omega) L) (from_lag hc decay (by omega) L)

theorem back_row (hc : 0 ≤ C) (decay : ∀ k : ℕ, 0 < k → R k ≤ C / (k : ℝ)^2)
    {n N : ℕ} (hn : N ≤ n) :
    (window R (n-N+1) N + window R (n+1) N) / oddFreq n ≤ 2*C / oddFreq N := by
  have h : 1 ≤ ((n-N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (n-N))
  have hs : S (n-N+1) ≤ 2 := by
    unfold S
    have h1 := one_div_le_one_div_of_le zero_lt_one h
    have h2 := one_div_le_one_div_of_le zero_lt_one (show 1 ≤ ((n-N+1 : ℕ) : ℝ)^2 by nlinarith)
    linarith
  have hh : oddFreq N ≤ oddFreq n := by
    unfold oddFreq
    linarith [show (N : ℝ) ≤ n by exact_mod_cast hn]
  have hg := from_lag hc decay (show 0 < n-N+1 by omega) (N+N)
  rw [window_split, show n-N+1+N = n+1 by omega] at hg
  apply le_trans (div_le_div_of_nonneg_right hg (oddFreq_pos _).le)
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hc) (oddFreq_pos _).le)
  rw [mul_comm C 2]
  exact div_le_div_of_nonneg_left (by positivity) (oddFreq_pos _) hh

/-- Each positive lag appears at most twice after cancellation of the
normal mass. The estimate is uniform in the two remaining window lengths. -/
theorem tail_row (hc : 0 ≤ C) (decay : ∀ k : ℕ, 0 < k → R k ≤ C / (k : ℝ)^2)
    {n N : ℕ} (hN : 0 < N) (hn : N ≤ n) (L M : ℕ) :
    (window R (n+1) L + window R (n+1) M) / oddFreq n ≤ 2*C / (N * oddFreq N) := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h0 := hN.trans_le hn
  apply le_trans (div_le_div_of_nonneg_right
    (add_le_add (after_lag hc decay h0 L) (after_lag hc decay h0 M)) (oddFreq_pos _).le)
  rw [← add_div, ← two_mul, ← div_mul_eq_div_div]
  exact div_le_div_of_nonneg_left (by positivity)
    (mul_pos h (oddFreq_pos _))
    (mul_le_mul hh (by unfold oddFreq; linarith) (oddFreq_pos _).le (h.le.trans hh))

/-- The two folded lags in a weighted row after summing destination bands. -/
def lagPair (R : ℕ → ℝ) (n m : ℕ) : ℝ := R (n-m+(m-n)) + R (n+m+1)

def normal (R : ℕ → ℝ) (n : ℕ) : ℝ := R 0 + 2 * window R 1 n

theorem front_lags (R : ℕ → ℝ) {n N : ℕ} (hn : n < N) (L : ℕ) :
    (∑ j ∈ Finset.range L, lagPair R n (N+j)) = window R (N-n) L + window R (N+n+1) L := by
  unfold window lagPair
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show n-(N+j)+(N+j-n) = N-n+j by omega, show n+(N+j)+1 = N+n+1+j by omega]

theorem back_lags (R : ℕ → ℝ) {n N : ℕ} (hn : N ≤ n) :
    (∑ j ∈ Finset.range N, lagPair R n j) = window R (n-N+1) N + window R (n+1) N := by
  unfold window lagPair
  rw [Finset.sum_add_distrib, ← Finset.sum_range_reflect (fun j => R (n-N+1+j)) N]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h := Finset.mem_range.mp hj
    congr 1
    omega
  · exact Finset.sum_congr rfl fun j _ => by congr 1; omega

theorem cancel_mass (R : ℕ → ℝ) (n L : ℕ) :
    (∑ m ∈ Finset.range (n+1+(n+L)), lagPair R n m) - normal R n =
      window R (n+1) L + window R (n+1) (n+1+(n+L)) := by
  have left : (∑ m ∈ Finset.range (n+1), R (n-m+(m-n))) = R 0 + window R 1 n := by
    rw [Finset.sum_range_succ, add_comm, Nat.sub_self, zero_add]
    congr 1
    unfold window
    rw [← Finset.sum_range_reflect (fun j => R (1+j)) n]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h := Finset.mem_range.mp hj
    congr 1
    omega
  have right : (∑ m ∈ Finset.range (n+L), R (n-(n+1+m)+(n+1+m-n))) = window R 1 (n+L) := by
    exact Finset.sum_congr rfl fun m _ => by congr 1; omega
  have shift (M : ℕ) : (∑ m ∈ Finset.range M, R (n+m+1)) = window R (n+1) M := by
    exact Finset.sum_congr rfl fun m _ => by congr 1; omega
  unfold lagPair normal
  rw [Finset.sum_add_distrib, shift, Finset.sum_range_add, left, right, window_split R 1,
    Nat.add_comm 1 n]
  ring

theorem section_row (hc : 0 ≤ C) (decay : ∀ k : ℕ, 0 < k → R k ≤ C / (k : ℝ)^2)
    {n N : ℕ} (hN : 0 < N) (hn : N ≤ n) (L : ℕ) :
    ((∑ m ∈ Finset.range (n+1+(n+L)), lagPair R n m) - normal R n) / oddFreq n ≤
      2*C / (N * oddFreq N) := by
  rw [cancel_mass]
  exact tail_row hc decay hN hn _ _

theorem line_decay {z : ℝ} {k : ℕ} (hk : 0 < k) :
    transfer z k ≤ (z/π)^2 / (k : ℝ)^2 := by
  unfold transfer
  push_cast
  rw [div_pow, ← div_mul_eq_div_div, mul_comm (π^2), ← mul_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (le_add_of_nonneg_left (sq_nonneg _))

theorem row_decay {B : Type} [Fintype B] {z x : B → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hc : (∑ i, x i * (z i / π)^2) ≤ C)
    {k : ℕ} (hk : 0 < k) :
    (∑ i, x i * transfer (z i) k) ≤ C / (k : ℝ)^2 := by
  apply le_trans _ (div_le_div_of_nonneg_right hc (sq_nonneg _))
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (line_decay hk) (hx i)

end Rows

section Physical

/- A frequency column in the section of length L starting at A has
   absolute index A + j. Each frequency contains all bands. The function
   c i j is the lag transfer from band i to band j, with no DOS factor. -/
variable {B : Type} [Fintype B]
variable {ρ : B → ℝ} {c : B → B → ℕ → ℝ}
variable {N H L : ℕ} {a C U : ℝ}

def total (c : B → B → ℕ → ℝ) (i : B) (k : ℕ) := ∑ j, c i j k

def weight (ρ : B → ℝ) (A : ℕ) (p : Fin H × B) :=
  √(ρ p.2 * oddFreq (A+p.1.val))

def interaction (ρ : B → ℝ) (c : B → B → ℕ → ℝ) (A D : ℕ)
    (p : Fin H × B) (q : Fin L × B) :=
  ρ p.2 * lagPair (c p.2 q.2) (A+p.1.val) (D+q.1.val) /
    (weight ρ A p * weight ρ D q)

theorem weight_pos (hp : ∀ i, 0 < ρ i) (A : ℕ) (p : Fin H × B) :
    0 < weight ρ A p :=
  Real.sqrt_pos.mpr (mul_pos (hp _) (oddFreq_pos _))

/-- The density factor in the usual symmetric folded kernel. -/
theorem interaction_formula (hp : ∀ i, 0 < ρ i) (A D : ℕ) (p : Fin H × B) (q : Fin L × B) :
    interaction ρ c A D p q =
      (√(ρ p.2) / √(ρ q.2)) * lagPair (c p.2 q.2) (A+p.1.val) (D+q.1.val) /
        √(oddFreq (A+p.1.val) * oddFreq (D+q.1.val)) := by
  unfold interaction weight
  rw [Real.sqrt_mul (hp _).le, Real.sqrt_mul (hp _).le, Real.sqrt_mul (oddFreq_pos _).le]
  conv_lhs =>
    lhs
    lhs
    rw [← Real.sq_sqrt (hp p.2).le]
  have hi := Real.sqrt_pos.mpr (hp p.2)
  have hj := Real.sqrt_pos.mpr (hp q.2)
  have hn := Real.sqrt_pos.mpr (oddFreq_pos (A+p.1.val))
  have hm := Real.sqrt_pos.mpr (oddFreq_pos (D+q.1.val))
  field_simp <;> ring

theorem interaction_symm (recip : ∀ i j k, ρ i * c i j k = ρ j * c j i k)
    (A D : ℕ) (p : Fin H × B) (q : Fin L × B) :
    interaction ρ c A D p q = interaction ρ c D A q p := by
  have h (n m : ℕ) :
      ρ p.2 * lagPair (c p.2 q.2) n m = ρ q.2 * lagPair (c q.2 p.2) m n := by
    unfold lagPair
    rw [mul_add, mul_add, recip p.2 q.2, recip p.2 q.2,
      Nat.add_comm (n-m) (m-n), Nat.add_comm n m]
  unfold interaction
  rw [h, mul_comm (weight ρ A p)]

theorem interaction_nonneg (hp : ∀ i, 0 < ρ i) (hc : ∀ i j k, 0 ≤ c i j k)
    (A D : ℕ) (p : Fin H × B) (q : Fin L × B) :
    0 ≤ interaction ρ c A D p q :=
  div_nonneg (mul_nonneg (hp _).le (add_nonneg (hc _ _ _) (hc _ _ _)))
    (mul_pos (weight_pos hp _ _) (weight_pos hp _ _)).le

theorem weighted_entry (hp : ∀ i, 0 < ρ i) (A D : ℕ) (p : Fin H × B) (q : Fin L × B) :
    interaction ρ c A D p q * weight ρ D q / weight ρ A p =
      lagPair (c p.2 q.2) (A+p.1.val) (D+q.1.val) / oddFreq (A+p.1.val) := by
  have hs : (weight ρ A p)^2 = ρ p.2 * oddFreq (A+p.1.val) :=
    Real.sq_sqrt (mul_pos (hp _) (oddFreq_pos _)).le
  unfold interaction
  rw [div_mul_eq_div_div, div_mul_cancel₀ _ (weight_pos hp D q).ne',
    ← div_mul_eq_div_div, ← sq, hs, mul_div_mul_left _ _ (hp p.2).ne']

/-- Summation over all destination bands recovers the physical row transfer. -/
theorem weighted_row (hp : ∀ i, 0 < ρ i) (A D : ℕ) (p : Fin H × B) :
    row (interaction ρ c A D) (weight ρ A) (weight ρ D (H := L)) p =
      (∑ m ∈ Finset.range L, lagPair (total c p.2) (A+p.1.val) (D+m)) /
        oddFreq (A+p.1.val) := by
  unfold row
  simp_rw [weighted_entry hp]
  rw [← Finset.sum_div, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range (fun m => lagPair (total c p.2) (A+p.1.val) (D+m)) L]
  congr 1
  exact Finset.sum_congr rfl fun m _ => by
    simp only [lagPair, total, Finset.sum_add_distrib]

theorem physical_front (hp : ∀ i, 0 < ρ i) (hC : 0 ≤ C)
    (decay : ∀ i k, 0 < k → total c i k ≤ C / (k : ℝ)^2)
    (cap : ∀ n < N, C * (S (N-n) + S (N+n+1)) / oddFreq n ≤ a)
    (p : Fin N × B) :
    row (interaction ρ c 0 N) (weight ρ 0) (weight ρ N (H := L)) p ≤ a := by
  rw [weighted_row hp, Nat.zero_add, front_lags _ p.1.isLt]
  exact (front_row hC (decay p.2) p.1.isLt L).trans (cap _ p.1.isLt)

theorem physical_back (hp : ∀ i, 0 < ρ i) (hC : 0 ≤ C)
    (recip : ∀ i j k, ρ i * c i j k = ρ j * c j i k)
    (decay : ∀ i k, 0 < k → total c i k ≤ C / (k : ℝ)^2)
    (p : Fin L × B) :
    row (fun q j => interaction ρ c 0 N j q) (weight ρ N) (weight ρ 0 (H := N)) p ≤
      2*C / oddFreq N := by
  have h : N ≤ N+p.1.val := Nat.le_add_right _ _
  have ht : (fun (q : Fin L × B) (j : Fin N × B) => interaction ρ c 0 N j q) =
      interaction ρ c N 0 := funext fun q => funext fun j => interaction_symm recip 0 N j q
  rw [ht, weighted_row hp]
  simp only [Nat.zero_add]
  rw [back_lags _ h]
  exact back_row hC (decay p.2) h

variable [DecidableEq B]

def kernel (ρ : B → ℝ) (c : B → B → ℕ → ℝ) (A : ℕ) (p q : Fin H × B) :=
  interaction ρ c A A p q -
    if p = q then normal (total c p.2) (A+p.1.val) / oddFreq (A+p.1.val) else 0

theorem kernel_symm (recip : ∀ i j k, ρ i * c i j k = ρ j * c j i k)
    (A : ℕ) (p q : Fin H × B) : kernel ρ c A p q = kernel ρ c A q p := by
  by_cases h : p = q
  · subst q; rfl
  · unfold kernel
    rw [if_neg h, if_neg (Ne.symm h), interaction_symm recip A A p q]

theorem kernel_off (hp : ∀ i, 0 < ρ i) (hc : ∀ i j k, 0 ≤ c i j k)
    (A : ℕ) (p q : Fin H × B) (h : p ≠ q) : 0 ≤ kernel ρ c A p q := by
  rw [kernel, if_neg h, sub_zero]
  exact interaction_nonneg hp hc A A p q

theorem kernel_row (hp : ∀ i, 0 < ρ i) (A : ℕ) (p : Fin L × B) :
    row (kernel ρ c A) (weight ρ A) (weight ρ A) p =
      ((∑ m ∈ Finset.range L, lagPair (total c p.2) (A+p.1.val) (A+m)) -
        normal (total c p.2) (A+p.1.val)) / oddFreq (A+p.1.val) := by
  let mass := normal (total c p.2) (A+p.1.val) / oddFreq (A+p.1.val)
  have hd : (∑ q : Fin L × B, (if p = q then mass else 0) * weight ρ A q / weight ρ A p)
      = mass := by
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
    · rw [if_pos rfl, mul_div_cancel_right₀ _ (weight_pos hp A p).ne']
    · intro q _ h
      rw [if_neg (Ne.symm h), zero_mul, zero_div]
  rw [sub_div, ← weighted_row hp A A p]
  unfold row kernel
  simp only [sub_mul, sub_div, Finset.sum_sub_distrib]
  exact congrArg (fun x => (∑ q : Fin L × B,
    interaction ρ c A A p q * weight ρ A q / weight ρ A p) - x) hd

/-- Enlarge the finite tail on both sides of its support before using
the exact cancellation. Only nonnegative pairing terms are added. -/
theorem physical_tail (hp : ∀ i, 0 < ρ i) (hc : ∀ i j k, 0 ≤ c i j k)
    (hC : 0 ≤ C) (decay : ∀ i k, 0 < k → total c i k ≤ C / (k : ℝ)^2)
    (hN : 0 < N) (p : Fin L × B) :
    row (kernel ρ c N) (weight ρ N) (weight ρ N) p ≤ 2*C / (N * oddFreq N) := by
  let n := N + p.1.val
  let f := lagPair (total c p.2) n
  have hn : N ≤ n := Nat.le_add_right _ _
  have ht (k : ℕ) : 0 ≤ total c p.2 k := Finset.sum_nonneg fun j _ => hc _ j k
  have hf (k : ℕ) : 0 ≤ f k := add_nonneg (ht _) (ht _)
  have hsum : (∑ m ∈ Finset.range L, f (N+m)) ≤
      ∑ m ∈ Finset.range (n+1+(n+L)), f m := by
    apply le_trans (b := ∑ m ∈ Finset.range (N+L), f m)
    · rw [Finset.sum_range_add]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun m _ => hf m)
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
      · exact fun k _ _ => hf k
  rw [kernel_row hp]
  apply le_trans _ (section_row hC (decay p.2) hN hn L)
  exact div_le_div_of_nonneg_right (sub_le_sub_right hsum _) (oddFreq_pos _).le

def sectionForm (ρ : B → ℝ) (c : B → B → ℕ → ℝ)
    (x : Fin N × B → ℝ) (y : Fin L × B → ℝ) :=
  pairing (kernel ρ c 0) x x + 2*pairing (interaction ρ c 0 N) x y +
    pairing (kernel ρ c N) y y

theorem physical_section (hp : ∀ i, 0 < ρ i) (hc : ∀ i j k, 0 ≤ c i j k)
    (recip : ∀ i j k, ρ i * c i j k = ρ j * c j i k)
    (hC : 0 ≤ C) (decay : ∀ i k, 0 < k → total c i k ≤ C / (k : ℝ)^2)
    (hN : 0 < N) (ha : 0 ≤ a)
    (cap : ∀ n < N, C * (S (N-n) + S (N+n+1)) / oddFreq n ≤ a)
    (head : ∀ x : Fin N × B → ℝ, pairing (kernel ρ c 0) x x ≤ U * energy x)
    (x : Fin N × B → ℝ) (y : Fin L × B → ℝ) :
    sectionForm ρ c x y ≤
      ceiling U a (2*C / oddFreq N) (2*C / (N * oddFreq N)) * (energy x + energy y) :=
  finite_support ha (div_nonneg (by positivity) (oddFreq_pos N).le)
    (weight_pos hp 0) (weight_pos hp N) head (kernel_symm recip N)
    (kernel_off hp hc N) (physical_tail hp hc hC decay hN)
    (interaction_nonneg hp hc 0 N) (physical_front hp hC decay cap)
    (physical_back hp hC recip decay) x y

/-- Any continuous form agreeing with these sections on a dense test set
inherits the same bound. Existence and continuity of the form are explicit. -/
theorem physical_dense {E : Type} [TopologicalSpace E] {D : Set E}
    {Q M : E → ℝ} (hQ : Continuous Q) (hM : Continuous M) (dense : Dense D)
    (hp : ∀ i, 0 < ρ i) (hc : ∀ i j k, 0 ≤ c i j k)
    (recip : ∀ i j k, ρ i * c i j k = ρ j * c j i k)
    (hC : 0 ≤ C) (decay : ∀ i k, 0 < k → total c i k ≤ C / (k : ℝ)^2)
    (hN : 0 < N) (ha : 0 ≤ a)
    (cap : ∀ n < N, C * (S (N-n) + S (N+n+1)) / oddFreq n ≤ a)
    (head : ∀ x : Fin N × B → ℝ, pairing (kernel ρ c 0) x x ≤ U * energy x)
    (agree : ∀ v ∈ D, ∃ L : ℕ, ∃ x : Fin N × B → ℝ, ∃ y : Fin L × B → ℝ,
      Q v = sectionForm ρ c x y ∧ M v = energy x + energy y)
    (v : E) :
    Q v ≤ ceiling U a (2*C / oddFreq N) (2*C / (N * oddFreq N)) * M v := by
  let R := ceiling U a (2*C / oddFreq N) (2*C / (N * oddFreq N))
  have h : D ⊆ {u | Q u ≤ R * M u} := by
    intro u hu
    obtain ⟨L, x, y, eQ, eM⟩ := agree u hu
    change Q u ≤ R * M u
    rw [eQ, eM]
    exact physical_section hp hc recip hC decay hN ha cap head x y
  exact closure_minimal h (isClosed_le hQ (continuous_const.mul hM)) (dense v)

end Physical

end Tail

section Bins

/-- Adding a nonnegative argument increases cosh on the positive ray. -/
theorem cosh_inc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : cosh x ≤ cosh y := by
  apply Real.cosh_le_cosh.mpr
  rwa [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]

theorem sinh_bounds {x : ℝ} (hx : 0 ≤ x) : x ≤ sinh x ∧ sinh x ≤ x * cosh x := by
  have hc := Real.continuous_cosh.intervalIntegrable (μ := MeasureTheory.volume) 0 x
  have h : (∫ s in (0 : ℝ)..x, cosh s) = sinh x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_sinh s) hc,
      sinh_zero, sub_zero]
  have hlo := intervalIntegral.integral_mono_on hx
    ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 x) hc (fun s _ => one_le_cosh s)
  have hhi := intervalIntegral.integral_mono_on hx hc
    ((continuous_const (y := cosh x)).intervalIntegrable 0 x) (fun _ hs => cosh_inc hs.1 hs.2)
  rw [h] at hlo hhi
  simpa using And.intro hlo hhi

theorem prefactor_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    y / sinh y ≤ x / sinh x := by
  have hy := hx.trans_le hxy
  have h := sub_nonneg.mpr hxy
  rw [div_le_div_iff (sinh_pos_iff.mpr hy) (sinh_pos_iff.mpr hx)]
  have h1 := mul_le_mul_of_nonneg_left (one_le_cosh (y-x)) (sinh_pos_iff.mpr hx).le
  have h2 := mul_le_mul_of_nonneg_left (sinh_bounds h).1 (cosh_pos x).le
  have h3 := sinh_add x (y-x)
  rw [show x+(y-x) = y by ring] at h3
  have h4 : sinh x + cosh x * (y-x) ≤ sinh y := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h4 hx.le,
    mul_le_mul_of_nonneg_right (sinh_bounds hx.le).2 h]

theorem prefactor_lower {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    exp (x-y) * (x / sinh x) ≤ y / sinh y := by
  have hy := hx.trans_le hxy
  rw [← mul_div_assoc, div_le_div_iff (sinh_pos_iff.mpr hx) (sinh_pos_iff.mpr hy)]
  have h1 : x * exp (-x) ≤ sinh x := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*x)) (exp_pos (-x)).le
    rw [← exp_add, show 2*x + -x = x by ring] at h
    rw [sinh_eq]
    linarith
  have h2 : exp (x-y) * sinh y ≤ sinh x + (y-x)*exp (-x) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (2*(x-y))) (exp_pos (-x)).le
    rw [← exp_add, show 2*(x-y) + -x = x-y + -y by ring] at h
    rw [sinh_eq, sinh_eq, ← mul_div_assoc, mul_sub, ← exp_add, ← exp_add, sub_add_cancel]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hx.le, mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hxy)]

/-- Exact within-bin comparison with δ = w/(4 k_B T). -/
theorem within_bin {x y s δ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hd : |x-y| ≤ δ) :
    exp (-δ) * symbol x s ≤ symbol y s := by
  obtain ⟨h1,h2⟩ := abs_le.mp hd
  unfold symbol
  rcases le_total x y with h|h
  · rw [← mul_assoc]
    have hp := div_pos hx (sinh_pos_iff.mpr hx)
    exact mul_le_mul ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr h1) hp.le).trans
      (prefactor_lower hx h)) (cosh_inc (mul_nonneg hx.le hs.1)
        (mul_le_mul_of_nonneg_right h hs.1)) (cosh_pos _).le (div_pos hy (sinh_pos_iff.mpr hy)).le
  · rw [mul_left_comm]
    have he : exp (-δ) * cosh (x*s) ≤ cosh (y*s) := by
      rw [cosh_eq, cosh_eq, ← mul_div_assoc, mul_add, ← exp_add, ← exp_add]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply add_le_add <;> rw [exp_le_exp] <;> nlinarith [hs.1,hs.2]
    exact mul_le_mul (prefactor_antitone hy h) he
      (mul_pos (exp_pos _) (cosh_pos _)).le (div_pos hy (sinh_pos_iff.mpr hy)).le

theorem resolved_bins {B J : Type} [Fintype B] [Fintype J] {cap z : B → ℝ}
    {X δ : ℝ} (hf : (feasible cap X).Nonempty) (hz : ∀ i, 0 < z i)
    (y x : B × J → ℝ) (hy : ∀ p, 0 < y p) (hx : ∀ p, 0 ≤ x p)
    (hd : ∀ p, |z p.1 - y p| ≤ δ)
    (mass : (fun i => ∑ j, x (i,j)) ∈ feasible cap X)
    (F : Finset ℕ) (u : ℕ → ℝ) :
    exp (-δ) * penalty F (envelope hf z) u ≤
      ∑ p, x p * quad F (folded (transfer (y p))) u := by
  rw [← penalty_lines F hy]
  have he : exp (-δ) * penalty F (envelope hf z) u =
      penalty F (fun s => exp (-δ) * envelope hf z s) u := by
    unfold penalty
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
  rw [he]
  apply penalty_mono F (continuous_const.mul (envelope_continuous hf z)) (cost_continuous _ _)
  intro s hs
  apply (mul_le_mul_of_nonneg_left (envelope_le hf z s mass) (exp_pos _).le).trans
  unfold cost
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (within_bin (hz i) (hy (i,j)) hs (hd (i,j))) (hx (i,j))

end Bins

end
end PaperFive

#print axioms PaperFive.symbol_pos
#print axioms PaperFive.symbol_floor
#print axioms PaperFive.primitive_deriv
#print axioms PaperFive.symbol_continuous
#print axioms PaperFive.lag_continuous
#print axioms PaperFive.fourier
#print axioms PaperFive.oddFreq_pos
#print axioms PaperFive.mode_continuous
#print axioms PaperFive.mode_product
#print axioms PaperFive.gram
#print axioms PaperFive.lag_mean
#print axioms PaperFive.orthogonal
#print axioms PaperFive.cost_continuous
#print axioms PaperFive.minimum_exists
#print axioms PaperFive.pick_mem
#print axioms PaperFive.envelope_le
#print axioms PaperFive.greedy
#print axioms PaperFive.envelope_continuous
#print axioms PaperFive.envelope_bounds
#print axioms PaperFive.wave_continuous
#print axioms PaperFive.penalty_mono
#print axioms PaperFive.penalty_expand
#print axioms PaperFive.penalty_line
#print axioms PaperFive.penalty_scalar
#print axioms PaperFive.penalty_lines
#print axioms PaperFive.block_identity
#print axioms PaperFive.interband
#print axioms PaperFive.Tail.combine
#print axioms PaperFive.Tail.energy_nonneg
#print axioms PaperFive.Tail.weighted_pair
#print axioms PaperFive.Tail.schur
#print axioms PaperFive.Tail.discriminant
#print axioms PaperFive.Tail.rectangular
#print axioms PaperFive.Tail.finite_support
#print axioms PaperFive.Tail.window_split
#print axioms PaperFive.Tail.next_lag
#print axioms PaperFive.Tail.after_lag
#print axioms PaperFive.Tail.from_lag
#print axioms PaperFive.Tail.front_row
#print axioms PaperFive.Tail.back_row
#print axioms PaperFive.Tail.tail_row
#print axioms PaperFive.spectral_chain
#print axioms PaperFive.Tail.front_lags
#print axioms PaperFive.Tail.back_lags
#print axioms PaperFive.Tail.cancel_mass
#print axioms PaperFive.Tail.section_row
#print axioms PaperFive.Tail.line_decay
#print axioms PaperFive.Tail.row_decay
#print axioms PaperFive.cosh_inc
#print axioms PaperFive.sinh_bounds
#print axioms PaperFive.prefactor_antitone
#print axioms PaperFive.prefactor_lower
#print axioms PaperFive.within_bin
#print axioms PaperFive.resolved_bins
#print axioms PaperFive.Tail.weight_pos
#print axioms PaperFive.Tail.interaction_formula
#print axioms PaperFive.Tail.interaction_symm
#print axioms PaperFive.Tail.interaction_nonneg
#print axioms PaperFive.Tail.weighted_entry
#print axioms PaperFive.Tail.weighted_row
#print axioms PaperFive.Tail.physical_front
#print axioms PaperFive.Tail.physical_back
#print axioms PaperFive.Tail.kernel_symm
#print axioms PaperFive.Tail.kernel_off
#print axioms PaperFive.Tail.kernel_row
#print axioms PaperFive.Tail.physical_tail
#print axioms PaperFive.Tail.physical_section
#print axioms PaperFive.Tail.physical_dense
