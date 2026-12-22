import AreaLimit
import AreaCover

/- Finite sections and limiting quadratic forms have exactly the same
   upper bounds. Area.form_limit supplies existence of the limits for
   finite-energy vectors when the transfers have inverse-square decay. -/
namespace Area
open Finset Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

def limBound (f : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ (y : ℕ → ℝ) (E V : ℝ), Tendsto (fun n => energy n y) atTop (𝓝 E) →
    Tendsto (fun n => form f n y) atTop (𝓝 V) → V ≤ c * E

private def pad (n : ℕ) (y : ℕ → ℝ) (i : ℕ) : ℝ := if i < n then y i else 0

private lemma pad_sum {n m : ℕ} (h : n ≤ m) (y : ℕ → ℝ)
    (a : ℕ → ℝ → ℝ) (ha : ∀ i, a i 0 = 0) :
    (∑ i ∈ range m, a i (pad n y i)) = ∑ i ∈ range n, a i (y i) := by
  induction m, h using Nat.le_induction with
  | base =>
    refine sum_congr rfl ?_
    intro i hi
    rw [pad, if_pos (mem_range.mp hi)]
  | succ m hm ih =>
    rw [sum_range_succ, ih, pad, if_neg (not_lt.mpr hm), ha, add_zero]

private lemma pad_energy {n m : ℕ} (h : n ≤ m) (y : ℕ → ℝ) :
    energy m (pad n y) = energy n y :=
  pad_sum h y (fun i t => p i * t^2) (by intro i; simp)

private lemma pad_form {n m : ℕ} (h : n ≤ m) (f y : ℕ → ℝ) :
    form f m (pad n y) = form f n y := by
  unfold form
  apply congrArg₂ (· - ·)
  · apply Eq.trans (pad_sum h y (fun i t => ∑ j ∈ range m, entry f i j * t * pad n y j)
      (by intro i; simp))
    refine sum_congr rfl ?_
    intro i _
    exact pad_sum h y (fun j t => entry f i j * y i * t) (by intro j; simp)
  · exact pad_sum h y (fun i t => loss f i * t^2) (by intro i; simp)

theorem finite_of_lim {f : ℕ → ℝ} {c : ℝ} (h : limBound f c) : limitQ f c := by
  intro n y
  apply h (pad n y) (energy n y) (form f n y)
  · apply tendsto_const_nhds.congr'
    exact (eventually_ge_atTop n).mono fun m hm => (pad_energy hm y).symm
  · apply tendsto_const_nhds.congr'
    exact (eventually_ge_atTop n).mono fun m hm => (pad_form hm f y).symm

theorem lim_of_finite {f : ℕ → ℝ} {c : ℝ} (h : limitQ f c) : limBound f c := by
  intro y E V he hv
  exact le_of_tendsto_of_tendsto' hv (he.const_mul c) (fun n => h n y)

#print axioms finite_of_lim
#print axioms lim_of_finite
end
end Area
