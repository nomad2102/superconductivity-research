import AreaDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace Area
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- An Einstein line in the normalization used for the area certificate. -/
def line (x : ℝ) (j : ℕ) := x / (x^2 + (j : ℝ)^2)

lemma line_pos {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : 0 ≤ line x j := by
  unfold line
  positivity

lemma line_decr {x : ℝ} (hx : 0 ≤ x) (j : ℕ) (hj : 0 < j) :
    line x (j+1) ≤ line x j := by
  unfold line
  apply div_le_div_of_nonneg_left hx (by positivity)
  gcongr
  omega

lemma line_decay {x : ℝ} (hx : 0 ≤ x) (j : ℕ) (hj : 0 < j) :
    line x j ≤ x / (j:ℝ)^2 := by
  exact div_le_div_of_nonneg_left hx (by positivity) (le_add_of_nonneg_left (sq_nonneg x))

private def u (a t : ℝ) := a / (a^2 + t^2)
private def v (a t : ℝ) := t / (a^2 + t^2)

private lemma uv_bounds {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    0 ≤ u a t ∧ u a t ≤ 1 / (2*t) ∧ 0 ≤ v a t ∧ v a t ≤ 1/t := by
  unfold u v
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · rw [div_le_div_iff (by positivity) (by positivity)]
    nlinarith [sq_nonneg (a-t)]
  · rw [div_le_div_iff (by positivity) (by positivity)]
    nlinarith [sq_nonneg a]

private lemma residue {a b x t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (ht : 0 < t) :
    |u a t * v x t * v b t + v a t * u x t * v b t +
       v a t * v x t * u b t - u a t * u x t * u b t| ≤ 2/t^3 := by
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := uv_bounds ha ht
  obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := uv_bounds hb ht
  obtain ⟨hx₁,hx₂,hx₃,hx₄⟩ := uv_bounds hx ht
  rw [abs_le]
  constructor
  · have h : u a t * u x t * u b t ≤ 1/(2*t) * (1/(2*t)) * (1/(2*t)) := by gcongr
    have h' : 1/(2*t) * (1/(2*t)) * (1/(2*t)) ≤ 2/t^3 := by
      calc
        _ = (1/8)/t^3 := by ring
        _ ≤ 2/t^3 := by gcongr; norm_num
    linarith [h.trans h',show 0 ≤ u a t * v x t * v b t by positivity,
      show 0 ≤ v a t * u x t * v b t by positivity, show 0 ≤ v a t * v x t * u b t by positivity]
  · calc
      _ ≤ 1/(2*t) * (1/t) * (1/t) + 1/t * (1/(2*t)) * (1/t) +
          1/t * (1/t) * (1/(2*t)) - 0 := by gcongr; positivity
      _ = (3/2)/t^3 := by ring
      _ ≤ 2/t^3 := by gcongr; norm_num

/-- Secant interpolation by an exact rational identity. No differentiation. -/
theorem secant {a b x : ℝ} (ha : 0 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hab : a < b) (j : ℕ) (hj : 0 < j) :
    |line x j - ((b-x)/(b-a)*line a j + (x-a)/(b-a)*line b j)| ≤
      ((b-a)^2/2) / (j:ℝ)^2 := by
  let t : ℝ := j
  have ht : 0 < t := by dsimp [t]; exact_mod_cast hj
  have ht1 : 1 ≤ t := by dsimp [t]; exact_mod_cast (show 1 ≤ j from hj)
  have hx := ha.trans hax
  have hb := hx.trans hxb
  have hdiff : 0 < b-a := sub_pos.mpr hab
  have eq : line x j - ((b-x)/(b-a)*line a j + (x-a)/(b-a)*line b j) =
      (x-a)*(b-x)*(u a t * v x t * v b t + v a t * u x t * v b t +
       v a t * v x t * u b t - u a t * u x t * u b t) := by
    change u x t - ((b-x)/(b-a)*u a t + (x-a)/(b-a)*u b t) = _
    unfold u v
    field_simp
    ring
  have hmul : 0 ≤ (x-a)*(b-x) := mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hxb)
  rw [eq, abs_mul, abs_of_nonneg hmul]
  calc
    _ ≤ ((b-a)^2/4) * (2/t^3) := mul_le_mul (by nlinarith [sq_nonneg (2*x-a-b)])
        (residue ha hb hx ht) (abs_nonneg _) (by positivity)
    _ = ((b-a)^2/2)/t^3 := by ring
    _ ≤ ((b-a)^2/2)/t^2 := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)])

#print axioms secant
end
end Area
