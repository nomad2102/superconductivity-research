import Pivot
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Data.Complex.BigOperators

/- A parameter-dependent contraction, and Euclidean estimates for the
   two real components of a normalized spin. -/
namespace Gap.Spin
open Finset Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem fixed_family {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (F : ℝ → X → X) (hc : ∀ z, Continuous (fun a => F a z))
    (hd : ∀ a z w, dist (F a z) (F a w) ≤ 9/10 * dist z w) :
    ∃ Z : ℝ → X, Continuous Z ∧ (∀ a, F a (Z a) = Z a) ∧
      ∀ a z, F a z = z → z = Z a := by
  have hex (a : ℝ) : ∃ z, F a z = z := by
    let x := Classical.choice (inferInstance : Nonempty X)
    have hL : LipschitzWith ⟨9/10, by norm_num⟩ (F a) :=
      LipschitzWith.of_dist_le_mul (hd a)
    have hC : CauchySeq (fun n : ℕ => (F a)^[n] x) :=
      cauchySeq_of_le_geometric (9/10) (dist x (F a x)) (by norm_num)
        (hL.dist_iterate_succ_le_geometric x)
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hC
    refine ⟨z, tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mp ?_) hz⟩
    simp only [Function.iterate_succ' (F a)]
    exact (hL.continuous.tendsto z).comp hz
  choose Z hZ using hex
  refine ⟨Z, ?_, hZ, ?_⟩
  · apply Metric.continuous_iff.mpr
    intro a ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp (hc (Z a)) a (ε/10) (by positivity)
    refine ⟨δ, hδ, ?_⟩
    intro b hb
    have h1 := dist_triangle (F b (Z b)) (F b (Z a)) (F a (Z a))
    have h2 := hd b (Z b) (Z a)
    rw [hZ, hZ] at h1
    rw [hZ] at h2
    have h3 := h b hb
    rw [hZ] at h3
    linarith only [h1, h2, h3]
  · intro a z hz
    have h := hd a z (Z a)
    rw [hz, hZ] at h
    exact dist_le_zero.mp (by linarith only [h])

def tau (x : ℝ) : ℝ := 1 / Real.sqrt (1 + x^2)
def spin (x : ℝ) : ℂ := ⟨tau x, tau x * x⟩

lemma tau_pos (x : ℝ) : 0 < tau x := by unfold tau; positivity

lemma tau_unit (x : ℝ) : (tau x)^2 * (1 + x^2) = 1 := by
  have h : 0 < 1 + x^2 := by positivity
  rw [tau, div_pow, one_pow, Real.sq_sqrt h.le, div_mul_cancel₀ _ h.ne']

lemma unit (x : ℝ) : (spin x).re^2 + (spin x).im^2 = 1 := by
  change (tau x)^2 + (tau x * x)^2 = 1
  linarith only [tau_unit x]

lemma tau_le (x : ℝ) : tau x ≤ 1 := by
  nlinarith only [tau_unit x, sq_nonneg (tau x * x), sq_nonneg (tau x - 1)]

lemma im_le (x : ℝ) : |tau x * x| ≤ 1 := by
  nlinarith only [tau_unit x, sq_nonneg (tau x), sq_abs (tau x*x), sq_nonneg (|tau x*x| - 1)]

lemma tau_cont : Continuous tau := by
  unfold tau
  exact continuous_const.div (continuous_const.add (continuous_id.pow 2)).sqrt
    (fun x => (show 0 < Real.sqrt (1 + x^2) by positivity).ne')

lemma spin_cont : Continuous spin := by
  have h : spin = fun x => (tau x : ℂ) + (↑(tau x * x) : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [spin]
  rw [h]
  exact (Complex.continuous_ofReal.comp tau_cont).add
    ((Complex.continuous_ofReal.comp (tau_cont.mul continuous_id)).mul continuous_const)

lemma dist_sq (z w : ℂ) : dist z w ^ 2 = (z.re - w.re)^2 + (z.im - w.im)^2 := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, sq, sq]

lemma radial {a b : ℝ} (ha : 0 < a) :
    ∃ R : ℝ, a ≤ R ∧ R * (spin (b/a)).re = a ∧ R * (spin (b/a)).im = b := by
  let R := a / tau (b/a)
  have he : R * tau (b/a) = a := div_mul_cancel₀ _ (tau_pos _).ne'
  refine ⟨R, (le_div_iff₀ (tau_pos _)).mpr (mul_le_of_le_one_right ha.le (tau_le _)), he, ?_⟩
  change R * (tau (b/a) * (b/a)) = b
  rw [← mul_assoc, he, mul_div_cancel₀ _ ha.ne']

lemma chord (u v : ℂ) (hu : u.re^2 + u.im^2 = 1) (hv : v.re^2 + v.im^2 = 1) (R S : ℝ) :
    (R * u.re - S * v.re)^2 + (R * u.im - S * v.im)^2 =
      (R-S)^2 + R*S*(dist u v)^2 := by
  rw [dist_sq]
  linarith only [congrArg (fun t : ℝ => (R^2 - R*S)*t) hu,
    congrArg (fun t : ℝ => (S^2 - R*S)*t) hv]

/-- Normalizing two vectors whose first components are at least h > 0
    divides their Euclidean distance by at least h. -/
lemma normalize_dist {a b c d h : ℝ} (hh : 0 < h) (ha : h ≤ a) (hc : h ≤ c) :
    h * dist (spin (b/a)) (spin (d/c)) ≤ dist (⟨a,b⟩ : ℂ) ⟨c,d⟩ := by
  obtain ⟨R, hR, hr, hi⟩ := radial (b := b) (hh.trans_le ha)
  obtain ⟨S, hS, hs, hj⟩ := radial (b := d) (hh.trans_le hc)
  have he := chord _ _ (unit (b/a)) (unit (d/c)) R S
  rw [hr, hs, hi, hj] at he
  have hd : dist (⟨a,b⟩ : ℂ) ⟨c,d⟩ ^ 2 = (a-c)^2 + (b-d)^2 := dist_sq _ _
  have hm := mul_le_mul (ha.trans hR) (hc.trans hS) hh.le ((hh.trans_le ha).trans_le hR).le
  have hx := mul_le_mul_of_nonneg_right hm (sq_nonneg (dist (spin (b/a)) (spin (d/c))))
  nlinarith only [hd, he, hx, sq_nonneg (R-S), dist_nonneg (x := (⟨a,b⟩ : ℂ)) (y := ⟨c,d⟩)]

def clip (l x : ℝ) := max l (min 1 x)

lemma clip_dist (l x y : ℝ) : |clip l x - clip l y| ≤ |x - y| := by
  unfold clip
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  · refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ le_rfl)
    simp

lemma clip_id {l x : ℝ} (hl : l ≤ x) (hu : x ≤ 1) : clip l x = x := by
  rw [clip, min_eq_right hu, max_eq_right hl]

lemma clip_abs (x : ℝ) : |clip (-1) x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma axis_sq {a m r l : ℝ} (ha : |a| ≤ m) (x y : ℝ) :
    (a * (clip l (r*x) - clip l (r*y)))^2 ≤ (m*r)^2 * (x-y)^2 := by
  have h : |a * (clip l (r*x) - clip l (r*y))| ≤ m * |r*(x-y)| := by
    rw [abs_mul, mul_sub]
    exact mul_le_mul ha (clip_dist _ _ _) (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hsq := pow_le_pow_left (abs_nonneg _) h 2
  rw [sq_abs, mul_pow m, sq_abs, mul_pow r] at hsq
  rw [mul_pow m, mul_assoc]
  exact hsq

lemma entry_dist {A B r l : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (z w : ℂ) :
    ‖(⟨B * (clip l (r*z.re) - clip l (r*w.re)),
        A * (clip (-1) (r*z.im) - clip (-1) (r*w.im))⟩ : ℂ)‖ ≤
      max |A| B * r * dist z w := by
  have h₁ : |B| ≤ max |A| B := by rw [abs_of_nonneg hB]; exact le_max_right _ _
  have h₂ := le_max_left |A| B
  have hs := add_le_add (axis_sq (l := l) (r := r) h₁ z.re w.re)
    (axis_sq (l := -1) (r := r) h₂ z.im w.im)
  have hm : 0 ≤ max |A| B := hB.trans (le_max_right _ _)
  have hh : ∀ a b : ℝ, 0 ≤ b → a^2 ≤ b^2 → a ≤ b := by
    intro a b hb h
    nlinarith only [hb, h]
  apply hh _ _ (mul_nonneg (mul_nonneg hm hr.le) dist_nonneg)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_mk, mul_pow, dist_sq, mul_add]
  simpa only [sq] using hs

#print axioms fixed_family
#print axioms normalize_dist
#print axioms entry_dist

end
end Gap.Spin
