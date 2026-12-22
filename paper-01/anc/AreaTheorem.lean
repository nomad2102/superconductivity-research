import AreaPhysical
import AreaEmbed
namespace Area
open MeasureTheory Filter
open scoped Real Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- All coupling measures in the paper, all positive temperatures and every
    real vector of finite weighted energy. At zero energy the inequality is
    homogeneous and requires no division. -/
def universal (c : ℝ) :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ θ ∂μ, 0 < θ) →
    Integrable (fun θ : ℝ => θ^2) μ → ∀ T : ℝ, 0 < T →
      limBound (transfers μ T) (c*areaOf μ/T)

theorem transfer_exists (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hq : Integrable (fun θ : ℝ => θ^2) μ) {T E : ℝ} (hT : 0 < T)
    (y : ℕ → ℝ) (hy : Tendsto (fun n => energy n y) atTop (𝓝 E)) :
    ∃ V : ℝ, Tendsto (fun n => form (transfers μ T) n y) atTop (𝓝 V) := by
  have hq0 : 0 ≤ moment μ := integral_nonneg (fun _ => sq_nonneg _)
  refine form_limit (D := moment μ / (2*π*T)^2) (by positivity) ?_ hy
  intro j hj
  obtain ⟨hn,hu⟩ := normalized_decay μ hq hT j hj
  rwa [abs_of_nonneg hn]

lemma dirac_test {c : ℝ} (h : universal c) : admissible c := by
  intro x hx n y
  let T := 1/(2*π)
  have hT : 0 < T := by dsimp [T]; positivity
  have hp : ∀ᵐ θ ∂(Measure.dirac x), 0 < θ := by simp [hx]
  have hi : Integrable (fun θ : ℝ => θ^2) (Measure.dirac x) := by
    apply (integrable_const (x^2)).congr
    simp [Filter.EventuallyEq]
  have hu := finite_of_lim (h (Measure.dirac x) hp hi T hT) n y
  have he : transfers (Measure.dirac x) T = fun j => x * line x j := by
    funext j
    have ht : 2*π*T = 1 := by dsimp [T]; field_simp
    simp only [transfers,integral_dirac,atom_eq hT,ht,div_one]
  have hm : areaOf (Measure.dirac x) = x/2 := by simp [areaOf]
  have hscale := form_lcomb (line x) (line x) x 0 n y
  simp only [zero_mul,add_zero] at hscale
  rw [he,hm,hscale] at hu
  apply (mul_le_mul_left hx).mp
  exact hu.trans_eq (by dsimp [T]; rw [div_div_eq_mul_div,div_one]; ring)

/-- The sharp constant is the same for one line and for all finite positive
    measures, with the infinite form defined by its section limit. -/
theorem paper_one : IsLeast {c : ℝ | universal c} best ∧
    0.2308678 < best ∧ best < 0.2308680 := by
  obtain ⟨⟨ha,hl⟩,hlo,hhi⟩ := optimal
  refine ⟨⟨?_,fun _ h => hl (dirac_test h)⟩,hlo,hhi⟩
  intro μ _ hp hq T hT
  exact lim_of_finite (area_measure μ hp hq hT ha)

theorem exclude_above (μ : Measure ℝ) [IsFiniteMeasure μ] (hp : ∀ᵐ θ ∂μ, 0 < θ)
    (hq : Integrable (fun θ : ℝ => θ^2) μ) {T T₀ : ℝ}
    (ht : 0 < T₀) (h : 0.2308680 * areaOf μ < T₀) (hT : T₀ ≤ T)
    {V : ℝ} (y : ℕ → ℝ) (hy : Tendsto (fun n => energy n y) atTop (𝓝 1))
    (hv : Tendsto (fun n => form (transfers μ T) n y) atTop (𝓝 V)) : V < 1 := by
  have ha : 0 ≤ areaOf μ :=
    div_nonneg (integral_nonneg_of_ae (hp.mono fun _ hx => hx.le)) (by norm_num)
  have ht' := ht.trans_le hT
  have hl := (show universal best from paper_one.1.1) μ hp hq T ht' y 1 V hy hv
  rw [mul_one] at hl
  apply hl.trans_lt
  rw [div_lt_iff ht',one_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right paper_one.2.2.le ha) (h.trans_le hT)

#print axioms paper_one
#print axioms transfer_exists
#print axioms exclude_above
end
end Area
