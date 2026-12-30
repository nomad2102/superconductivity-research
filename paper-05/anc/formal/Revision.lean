import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Additions to the multiband comparison. The finite weight inequality
    uses scaled coordinates x_i = u_i z_i, with no division by u_i. -/

namespace PaperFiveRevision
open Finset
noncomputable section
set_option autoImplicit false

theorem block_bound {q w d b L : ℝ} (hw : w < q)
    (hm : b^2 ≤ L) (hdet : L ≤ (q-w)*(q-d)) (x y : ℝ) :
    w*x^2 + 2*b*x*y + d*y^2 ≤ q*(x^2+y^2) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hw)
  have h := mul_le_mul_of_nonneg_right (hm.trans hdet) (sq_nonneg y)
  linarith only [h, sq_nonneg ((q-w)*x-b*y)]

theorem fixed_assignment {w d b : ℝ}
    (hw : w ≤ (994276/1000000)) (hd : d ≤ (128/100000)) (hb : b^2 ≤ (8408/100000000))
    (x y : ℝ) :
    w*x^2 + 2*b*x*y + d*y^2 ≤ (994361/1000000)*(x^2+y^2) := by
  apply block_bound (by linarith) hb
  calc
    ((8408/100000000) : ℝ) ≤ ((994361/1000000)-(994276/1000000))*((994361/1000000)-(128/100000)) := by norm_num
    _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)

theorem scaling {a w y : ℝ} (ha : (989/1000) ≤ a) (hb : a ≤ (1005/1000))
    (hw : w ≤ (994361/1000000)) (hy : (1011617/1000000) ≤ y) : a*w < 1 ∧ 1 < a*y := by
  have h : 0 ≤ a := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hw h,hb]
  · linarith only [mul_le_mul_of_nonneg_left hy h,ha]

theorem pair_bound {l p h u v : ℝ} (hl : l ≤ p) (hp : p ≤ h)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (a b : ℝ) :
    2*h*(u*a)*(v*b) - (h-l)*u*v*(a^2+b^2) ≤ 2*p*(u*a)*(v*b) := by
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) hu) hv) (sq_nonneg (a-b))
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) hu) hv)
    (add_nonneg (sq_nonneg a) (sq_nonneg b))
  linarith only [h₁,h₂]

variable {ι : Type*}

def penalty (s : Finset ι) (p : ι → ι → ℝ) (u z : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, 2*p i j*(u i*z i)*(u j*z j)

def comparison (s : Finset ι) (l h : ι → ι → ℝ) (u z : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, (2*h i j*(u i*z i)*(u j*z j)
    - (h i j-l i j)*u i*u j*((z i)^2+(z j)^2))

theorem weighted_comparison (s : Finset ι) (l p h : ι → ι → ℝ) (u z : ι → ℝ)
    (hl : ∀ i j, l i j ≤ p i j) (hp : ∀ i j, p i j ≤ h i j)
    (hu : ∀ i, 0 ≤ u i) :
    comparison s l h u z ≤ penalty s p u z := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  exact pair_bound (hl i j) (hp i j) (hu i) (hu j) (z i) (z j)

theorem comparison_tight (s : Finset ι) (l h : ι → ι → ℝ) (u : ι → ℝ) :
    comparison s l h u (fun _ => 1) = penalty s l u (fun _ => 1) := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end
end PaperFiveRevision

#print axioms PaperFiveRevision.block_bound
#print axioms PaperFiveRevision.fixed_assignment
#print axioms PaperFiveRevision.scaling
#print axioms PaperFiveRevision.pair_bound
#print axioms PaperFiveRevision.weighted_comparison
#print axioms PaperFiveRevision.comparison_tight
