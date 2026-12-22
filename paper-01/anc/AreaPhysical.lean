import AreaOptimal
import AreaMixture
namespace Area
open MeasureTheory Finset
open scoped Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Nonnegative transfers may be diminished independently before summation. -/
lemma envelope_mul {f : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hu : envelope f b) :
    envelope (fun j => a * f j) (a*b) := by
  intro g hg hg' n y
  let v := fun j => a⁻¹*g j
  have hv : ∀ j, 0 < j → v j ≤ f j := by
    intro j hj
    rw [show v j = g j / a by dsimp [v]; ring,div_le_iff₀ ha, mul_comm]
    exact hg' j hj
  have h := hu v (fun j hj => mul_nonneg (inv_nonneg.mpr ha.le) (hg j hj)) hv n y
  have e := form_lcomb g g a⁻¹ 0 n y
  simp only [zero_mul,add_zero] at e
  dsimp [v] at h
  rw [e, inv_mul_le_iff ha] at h
  rwa [mul_assoc]

lemma cap_mul {f : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hu : limitQ f b) :
    limitQ (fun j => a * f j) (a*b) := by
  intro n y
  have e := form_lcomb f f a 0 n y
  simp only [zero_mul,add_zero] at e
  rw [e,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu n y) ha

/-- dλ is the coupling measure on energy expressed in kelvin. -/
def atom (T θ : ℝ) (j : ℕ) : ℝ := θ^2 / (θ^2+(2*π*T*(j:ℝ))^2)
def transfers (μ : Measure ℝ) (T : ℝ) (j : ℕ) := ∫ θ, atom T θ j ∂μ
def areaOf (μ : Measure ℝ) : ℝ := (∫ θ, θ ∂μ)/2
def moment (μ : Measure ℝ) : ℝ := ∫ θ, θ^2 ∂μ

lemma atom_eq {T θ : ℝ} (hT : 0 < T) :
    atom T θ = fun j => θ/(2*π*T) * line (θ/(2*π*T)) j := by
  funext j
  let r := 2*π*T
  have hr : 0 < r := by dsimp [r]; positivity
  change θ^2 / (θ^2+(r*(j:ℝ))^2) = θ/r * (θ/r / ((θ/r)^2+(j:ℝ)^2))
  rw [← mul_div_assoc, ← sq,
    show (θ/r)^2+(j:ℝ)^2 = (θ^2+(r*(j:ℝ))^2)/r^2 by field_simp; ring,
    div_div_eq_mul_div,div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')]

lemma atom_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] {T : ℝ} (hT : 0 < T)
    (j : ℕ) (hj : 0 < j) : Integrable (fun θ => atom T θ j) μ := by
  have hp (θ : ℝ) : 0 < θ^2+(2*π*T*(j:ℝ))^2 := by positivity
  have hc : Continuous (fun θ => atom T θ j) :=
    (continuous_id.pow 2).div ((continuous_id.pow 2).add continuous_const) (fun θ => (hp θ).ne')
  apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun θ => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ atom T θ j by unfold atom; positivity)]
    exact (div_le_one (hp θ)).mpr (le_add_of_nonneg_right (sq_nonneg _))

lemma first_moment (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hq : Integrable (fun θ : ℝ => θ^2) μ) : Integrable (fun θ => θ) μ := by
  apply (hq.add (integrable_const (1:ℝ))).mono' continuous_id.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun θ => by
    change ‖θ‖ ≤ θ^2 + 1
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [sq_nonneg (θ-1), sq_nonneg (θ+1)]

theorem area_measure (μ : Measure ℝ) [IsFiniteMeasure μ] (hpos : ∀ᵐ θ ∂μ, 0 < θ)
    (hq : Integrable (fun θ : ℝ => θ^2) μ) {T : ℝ} (hT : 0 < T)
    {c : ℝ} (hc : admissible c) :
    limitQ (transfers μ T) (c*areaOf μ/T) := by
  let r := 2*π*T
  have hr : 0 < r := by dsimp [r]; positivity
  have hi : Integrable (fun θ => θ/r*(c*π)) μ :=
    ((first_moment μ hq).div_const r).mul_const _
  have he : (∫ θ, θ/r*(c*π) ∂μ) = c*areaOf μ/T := by
    rw [integral_mul_right,integral_div]
    unfold areaOf
    dsimp [r]
    field_simp
    ring
  rw [← he]
  refine mixture μ (atom T) _ (atom_integrable μ hT) hi ?_
  exact hpos.mono fun θ hθ => by
    rw [atom_eq hT]
    exact cap_mul (div_pos hθ hr).le (hc _ (div_pos hθ hr))

theorem normalized_decay (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hq : Integrable (fun θ : ℝ => θ^2) μ) {T : ℝ} (hT : 0 < T)
    (j : ℕ) (hj : 0 < j) :
    0 ≤ transfers μ T j ∧ transfers μ T j ≤ (moment μ/(2*π*T)^2) / (j:ℝ)^2 := by
  constructor
  · exact integral_nonneg (fun θ => by unfold atom; positivity)
  · unfold moment
    rw [← integral_div,← integral_div]
    apply integral_mono (atom_integrable μ hT j hj) ((hq.div_const _).div_const _)
    intro θ
    change atom T θ j ≤ θ^2/(2*π*T)^2/(j:ℝ)^2
    rw [show θ^2/(2*π*T)^2/(j:ℝ)^2 = θ^2/((2*π*T)*(j:ℝ))^2 by ring]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (le_add_of_nonneg_left (sq_nonneg _))

theorem moment_cap {f : ℕ → ℝ} {Q T : ℝ} (hT : 0 < T) (hQ : 0 < Q)
    (hf : ∀ j, 0 < j → 0 ≤ f j ∧ f j ≤ (Q/(2*π*T)^2)/(j:ℝ)^2) :
    limitQ f (0.1827263^2 * Q / T^2) := by
  have hu := envelope_mul (show 0 < Q/(2*π*T)^2 by positivity) gamma_uniform
  have ht : ∀ j, 0 < j → f j ≤ Q/(2*π*T)^2 * invSq j := by
    intro j hj
    simpa [invSq,div_eq_mul_inv] using (hf j hj).2
  have h := hu f (fun j hj => (hf j hj).1) ht
  have ha : 1.31814025 ≤ (2*π)^2 * 0.1827263^2 := by
    calc
      _ ≤ (2*(3.14159265358979323846:ℝ))^2 * 0.1827263^2 := by norm_num
      _ ≤ _ := by gcongr; exact Real.pi_gt_d20.le
  have hs : Q / (2*π*T)^2 * 1.31814025 ≤ 0.1827263^2 * Q/T^2 := by
    calc
      _ ≤ Q/(2*π*T)^2 * ((2*π)^2 * 0.1827263^2) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by field_simp; ring
  exact fun n y => (h n y).trans (mul_le_mul_of_nonneg_right hs (en_nonneg n y))

theorem mixed {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a q : ι → ℝ)
    (h : ∀ i ∈ s, limitQ (f i) (a i) ∧ limitQ (f i) (q i)) :
    limitQ (fun j => ∑ i ∈ s, f i j) (∑ i ∈ s, min (a i) (q i)) := by
  refine finite_mixture s f (fun i => min (a i) (q i)) ?_
  intro i hi n y
  dsimp only
  rcases le_total (a i) (q i) with hle|hle
  · rw [min_eq_left hle]; exact (h i hi).1 n y
  rw [min_eq_right hle]; exact (h i hi).2 n y

#print axioms area_measure
#print axioms normalized_decay
#print axioms moment_cap
#print axioms mixed
end
end Area
