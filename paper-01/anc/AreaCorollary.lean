import AreaTheorem
namespace Area
open MeasureTheory Filter Finset
open scoped Real Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The decimal test is valid even if each transfer is reduced by a different
    factor. No monotonicity of the altered transfers is assumed. -/
theorem dominated_area (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hp : ∀ᵐ θ ∂μ, 0 < θ) (hq : Integrable (fun θ : ℝ => θ^2) μ)
    {T : ℝ} (hT : 0 < T) :
    envelope (transfers μ T) (0.2308680 * areaOf μ / T) := by
  intro f hf hle n y
  let r (j : ℕ) := f j / transfers μ T j
  let u (θ : ℝ) (j : ℕ) := r j * atom T θ j
  have he (j : ℕ) (hj : 0 < j) : f j = r j * transfers μ T j := by
    dsimp only [r]
    by_cases hz : transfers μ T j = 0
    · rw [hz,mul_zero]
      exact le_antisymm ((hle j hj).trans_eq hz) (hf j hj)
    rw [div_mul_cancel₀ _ hz]
  have hr (j : ℕ) (hj : 0 < j) : 0 ≤ r j ∧ r j ≤ 1 := by
    have ha := (normalized_decay μ hq hT j hj).1
    refine ⟨div_nonneg (hf j hj) ha, ?_⟩
    dsimp only [r]
    rcases ha.eq_or_lt with heq|hlt
    · rw [← heq, div_zero]; norm_num
    exact (div_le_one hlt).mpr (hle j hj)
  have hi (j : ℕ) (hj : 0 < j) : Integrable (fun θ => u θ j) μ :=
    (atom_integrable μ hT j hj).const_mul (r j)
  let c (θ : ℝ) := θ/(2*π*T)*0.725293212
  have hc : Integrable c μ := ((first_moment μ hq).div_const _).mul_const _
  have ht : ∀ᵐ θ ∂μ, limitQ (u θ) (c θ) := by
    refine hp.mono fun θ hθ => ?_
    have hθ' : 0 < θ/(2*π*T) := by positivity
    have hall : envelope (atom T θ) (c θ) := by
      rw [atom_eq hT]
      exact envelope_mul hθ' (area_uniform hθ'.le)
    exact hall _ (fun j hj => mul_nonneg (hr j hj).1 (by unfold atom; positivity))
      (fun j hj => mul_le_of_le_one_left (by unfold atom; positivity) (hr j hj).2)
  have hb := mixture μ u c hi hc ht n y
  have heq : form f n y = form (fun j => ∫ θ, u θ j ∂μ) n y := by
    have he' (j : ℕ) (hj : 0 < j) : f j = ∫ θ, u θ j ∂μ := by
      dsimp only [u]
      rw [integral_mul_left]
      exact he j hj
    have he'' (i k : ℕ) : entry f i k = entry (fun j => ∫ θ, u θ j ∂μ) i k := by
      unfold entry
      rw [he' (i+k+1) (by omega)]
      split_ifs
      · rw [he' (k-i) (by omega)]
      · rw [he' (i-k) (by omega)]
      · rfl
    have hl (i : ℕ) : loss f i = loss (fun j => ∫ θ, u θ j ∂μ) i := by
      unfold loss
      congr 1
      exact sum_congr rfl fun j _ => he' (j+1) (by omega)
    simp only [form,he'',hl]
  rw [heq]
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (en_nonneg n y)
  have hm : 0 ≤ areaOf μ :=
    div_nonneg (integral_nonneg_of_ae (hp.mono fun _ h => h.le)) (by norm_num)
  have hc' : 0.725293212 / π ≤ 0.2308680 := by
    rw [div_le_iff₀ Real.pi_pos]
    exact (lt_trans (by norm_num) (mul_lt_mul_of_pos_left Real.pi_gt_d20
      (by norm_num : (0:ℝ) < 0.2308680))).le
  calc
    _ = (0.725293212 / π) * areaOf μ / T := by
      dsimp only [c]
      rw [integral_mul_right,integral_div]
      unfold areaOf
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hm) hT.le

/-- A piece may have one usable bound or both. With one bound use it twice. -/
theorem partial_exclusion {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a q : ι → ℝ)
    (h : ∀ i ∈ s, limitQ (f i) (a i) ∧ limitQ (f i) (q i))
    (hs : (∑ i ∈ s, min (a i) (q i)) < 1)
    {V : ℝ} (y : ℕ → ℝ) (hy : Tendsto (fun n => energy n y) atTop (𝓝 1))
    (hv : Tendsto (fun n => form (fun j => ∑ i ∈ s, f i j) n y) atTop (𝓝 V)) : V < 1 :=
  exclude (mixed s f a q h) hs y hy hv

#print axioms dominated_area
#print axioms partial_exclusion
end
end Area
