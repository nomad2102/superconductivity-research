import Window
import Cofactor
import PivotBox
import Mathlib.Data.Real.Sqrt

/- Complex gaps in real coordinates, with exactly the normalization (1). -/
namespace Gap
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def scale {ι : Type*} (x y : ι → ℝ) (i : ι) : ℝ :=
  1 / Real.sqrt (1 + ((x i)^2 + (y i)^2))

def solves {ι : Type*} [Fintype ι] (d : ι → ℝ) (A B : ι → ι → ℝ)
    (x y : ι → ℝ) : Prop :=
  let t := scale x y
  (∀ i, (d i + applyRow B t i) * x i = applyRow A (fun j => t j * x j) i) ∧
  (∀ i, (d i + applyRow B t i) * y i = applyRow A (fun j => t j * y j) i)

lemma scale_facts {ι : Type*} (x y : ι → ℝ) (i : ι) :
    0 < scale x y i ∧ scale x y i ≤ 1 ∧
    (scale x y i)^2 * (1 + ((x i)^2 + (y i)^2)) = 1 := by
  have h : 1 ≤ 1 + ((x i)^2 + (y i)^2) :=
    le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hp := zero_lt_one.trans_le h
  unfold scale
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_, ?_⟩
  · simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
  · rw [div_pow,one_pow,Real.sq_sqrt hp.le,div_mul_cancel₀ _ hp.ne']

namespace Window
open Separation

theorem exclude {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1157 / 1000)
    (hdet : 0 ≤ (linearization (diag eisD (eisB l)) (eisA l)).det)
    {x y : I → ℝ} (h : solves eisD (eisA l) (eisB l) x y) : x = 0 ∧ y = 0 := by
  obtain ⟨hB,hu',hg,hc,hr,hcost⟩ := closed_window hl hu
  let t := scale x y
  let m := fun i => Real.sqrt ((x i)^2 + (y i)^2)
  have hd (i : I) : 0 < eisD i := by unfold eisD; positivity
  have ht (i : I) : 0 < t i := (scale_facts x y i).1
  have ht1 (i : I) : t i ≤ 1 := (scale_facts x y i).2.1
  have hm (i : I) : 0 ≤ m i := Real.sqrt_nonneg _
  have hm2 (i : I) : (m i)^2 = (x i)^2 + (y i)^2 := Real.sq_sqrt (by positivity)
  have ht2 (i : I) : (t i)^2 * (1 + (m i)^2) = 1 := by
    rw [hm2]; exact (scale_facts x y i).2.2
  have hp (i : I) := (vector_real i).1
  have hpr (i : I) := (vector_real i).2.1
  have hp0 : val P 0 = 1 := by
    rw [val, show P 0 = 1000 by decide]; norm_num
  have hr0 : val R 0 = 1 := by
    rw [val, show R 0 = 1000 by decide]; norm_num
  unfold E at hg hr
  unfold margin F C D at hcost
  unfold D at hc
  obtain ⟨hgap,hlo⟩ := pivot_box (g := 251/100) (k := (0 : I)) hd hB ht ht1 hm hm2 ht2 h.1 h.2 hu'
    (fun i => (vector_real i).2.2.1) (fun i => (vector_real i).2.2.2.1)
    (fun i => (vector_real i).2.2.2.2.1) (fun i => (vector_real i).2.2.2.2.2) hg
  refine single_coordinate (ι := Fin 8) (d := eisD) (B := eisB l) (A := eisA l)
    (k := 0) (g := 251/100) (γ := 15/2) hd hB hp hpr hp0 hr0 hc hr
    (by norm_num : (1:ℝ) + (251/100)^2 ≤ 15/2) hcost hdet hgap hlo
    ht ht1 hm hm2 ht2 h.1 h.2

#print axioms exclude
end Window
end
end Gap
