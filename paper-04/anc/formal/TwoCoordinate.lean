import Strict
import PivotBox
import Mathlib.Data.Real.Sqrt

/- Section 3, the two-coordinate algebraic example.  The index false
   denotes the first coordinate and true denotes the second. -/
namespace Gap.Example
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def A (i j : Bool) : ℝ :=
  if i = j then 1133/1000 else if i then -(1/10) else 1/10

def B (i j : Bool) : ℝ :=
  if i then (if j then 11/100 else 2/100) else (if j then 3/100 else 10/100)

def d : Bool → ℝ := fun _ => 1
def g : Bool → ℝ := fun _ => 1233/1000

theorem misses_columns (k : Bool) (p : Bool → ℝ) (hp : ∀ i, 0 < p i) :
    ¬(∀ j, j ≠ k → ∑ i, |A i j| * p i < diag d B j * p j) := by
  intro h
  have hp0 := hp false
  have hp1 := hp true
  cases k
  · have hc := h true (by decide)
    norm_num [A,B,d,diag,Fintype.sum_bool] at hc
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1133/1000),
      abs_of_pos (by norm_num : (0:ℝ) < 1/10)] at hc
    linarith
  · have hc := h false (by decide)
    norm_num [A,B,d,diag,Fintype.sum_bool] at hc
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1133/1000),
      abs_of_pos (by norm_num : (0:ℝ) < 1/10)] at hc
    linarith

theorem misses_basic (w : Bool → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ v : Bool → ℝ, (∑ i, w i * v i * residual d A B v i) < 0 := by
  refine ⟨fun i => if i then 0 else 1,?_⟩
  norm_num [residual,applyRow,diag,d,A,B,Fintype.sum_bool]
  linarith [hw false]

theorem residual_margin (v : Bool → ℝ) :
    (28/10000) * ((v false)^2 + (v true)^2) ≤ energy d (fun _ => 1) g A B v := by
  norm_num [energy,residual,diag,applyRow,A,B,d,g,Fintype.sum_bool]
  linarith only [sq_nonneg (v false),sq_nonneg (v true)]

theorem excludes {x y t : Bool → ℝ}
    (ht : ∀ i, 0 < t i)
    (hn : ∀ i, (t i)^2 * (1 + (x i)^2 + (y i)^2) = 1)
    (hx : ∀ i, (d i + applyRow B t i) * x i = applyRow A (coord t x) i)
    (hy : ∀ i, (d i + applyRow B t i) * y i = applyRow A (coord t y) i) :
    x = 0 ∧ y = 0 := by
  have hd : ∀ i, 0 < d i := fun _ => zero_lt_one
  have hg : ∀ i, 0 < g i := fun _ => by norm_num [g]
  have hb : ∀ i j, 0 ≤ B i j := by intro i j; cases i <;> cases j <;> norm_num [B]
  have ht1 (i : Bool) : t i ≤ 1 := by
    nlinarith only [hn i,sq_nonneg (t i*x i),sq_nonneg (t i*y i),sq_nonneg (t i-1)]
  have bal : ∀ j, (∑ i, 1 * B i j) ≤ 1 * diag d B j := by
    intro j; cases j <;> norm_num [diag,d,B,Fintype.sum_bool]
  have hp (v) : 0 ≤ energy d (fun _ => 1) g A B v :=
    le_trans (by positivity) (residual_margin v)
  apply semidefinite_exclusion hd hb (fun _ => zero_lt_one) hg bal hp ht ht1 hn _ hx hy
  intro i
  let m := fun j => Real.sqrt ((x j)^2 + (y j)^2)
  have hm (j) : 0 ≤ m j := Real.sqrt_nonneg _
  have hm2 (j) : (m j)^2 = (x j)^2+(y j)^2 := Real.sq_sqrt (by positivity)
  have hunit (j) : (t j)^2 * (1 + (m j)^2) = 1 := by rw [hm2,← add_assoc];exact hn j
  have hsum (j) : (∑ l, |A j l|) ≤ d j * g j := by
    cases j <;> norm_num [d,g,A,Fintype.sum_bool] <;>
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1133/1000),
        abs_of_pos (by norm_num : (0:ℝ) < 1/10)] <;> norm_num
  have hrow : (∑ j, |A i j| * (fun _ => (1:ℝ)) j) ≤
      (d i + applyRow B (fun _ => 0) i) * g i := by
    simpa [applyRow] using hsum i
  have hgap := pivot_box (k := i) (g := g i) (V := fun _ => 0)
    (W := fun _ => 1) hd hb ht ht1 (hm) hm2 hunit hx hy hsum
    (fun _ => le_rfl) (fun _ => zero_le_one)
    (fun _ => by simp) (fun j => by norm_num [g]) hrow
  rw [← hm2]
  exact pow_le_pow_left (hm i) hgap.1 2

#print axioms misses_columns
#print axioms misses_basic
#print axioms residual_margin
#print axioms excludes
end
end Gap.Example
