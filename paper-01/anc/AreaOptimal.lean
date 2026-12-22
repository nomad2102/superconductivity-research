import AreaUpper
import AreaLower
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Topology.Order.Basic

namespace Area
open Filter
open scoped Real Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Every finite section and arbitrary coordinates. The energy is the squared
    norm after restoring the factors √(2i+1). -/
def admissible (c : ℝ) := ∀ x : ℝ, 0 < x → limitQ (line x) (c*π)
def best : ℝ := sInf {c : ℝ | admissible c}

lemma area_floor {c : ℝ} (hc : admissible c) : 0.7252927 / π ≤ c := by
  obtain ⟨x,n,y,hx,he,h⟩ := area_lower
  exact (div_le_iff₀ Real.pi_pos).mpr ((mul_le_mul_right he).mp (h.le.trans (hc x hx n y)))

lemma area_ceiling : admissible (0.725293212 / π) := by
  intro x hx
  rw [div_mul_cancel₀ _ Real.pi_ne_zero]
  exact area_uniform hx.le _ (fun j _ => line_pos hx.le j) (fun _ _ => le_rfl)

theorem optimal : IsLeast {c : ℝ | admissible c} best ∧
    0.2308678 < best ∧ best < 0.2308680 := by
  let S := {c : ℝ | admissible c}
  have hn : S.Nonempty := ⟨_,area_ceiling⟩
  have hlo : 0.7252927 / π ∈ lowerBounds S := fun _ h => area_floor h
  have hbb : BddBelow S := ⟨_,hlo⟩
  have hl : 0.7252927 / π ≤ best := le_csInf hn hlo
  have hu : best ≤ 0.725293212 / π := csInf_le hbb area_ceiling
  have hm : admissible best := by
    intro x hx n y
    by_cases he : 0 < energy n y
    · rw [mul_assoc,← div_le_iff₀ (mul_pos Real.pi_pos he)]
      refine le_csInf hn (fun c hc => ?_)
      rw [div_le_iff₀ (mul_pos Real.pi_pos he), ← mul_assoc]
      exact (show admissible c from hc) x hx n y
    · have hz := le_antisymm (le_of_not_gt he) (en_nonneg n y)
      have hh := area_ceiling x hx n y
      simpa only [hz,mul_zero] using hh
  refine ⟨⟨hm, fun _ h => csInf_le hbb h⟩,lt_of_lt_of_le ?_ hl,lt_of_le_of_lt hu ?_⟩
  · rw [lt_div_iff Real.pi_pos]
    exact lt_trans (mul_lt_mul_of_pos_left Real.pi_lt_d20 (by norm_num : (0:ℝ) < 0.2308678)) (by norm_num)
  · rw [div_lt_iff Real.pi_pos]
    exact lt_trans (by norm_num) (mul_lt_mul_of_pos_left Real.pi_gt_d20 (by norm_num : (0:ℝ) < 0.2308680))

def gammaBest : ℝ := sInf {c : ℝ | limitQ invSq c}

theorem gamma_optimal : IsLeast {c : ℝ | limitQ invSq c} gammaBest ∧
    1.3181401 < gammaBest ∧ gammaBest < 1.3181403 := by
  let S := {c : ℝ | limitQ invSq c}
  have hu : limitQ invSq 1.31814025 :=
    gamma_uniform _ (fun _ _ => by unfold invSq; positivity) (fun _ _ => le_rfl)
  have hn : S.Nonempty := ⟨_,hu⟩
  obtain ⟨n,y,he,h⟩ := gamma_lower
  have hl (c : ℝ) (hc : limitQ invSq c) : 1.3181401 < c :=
    (mul_lt_mul_right he).mp (h.trans_le (hc n y))
  have hbb : BddBelow S := ⟨1.3181401,fun c hc => (hl c hc).le⟩
  have hm : limitQ invSq gammaBest := by
    intro m z
    by_cases he' : 0 < energy m z
    · rw [← div_le_iff₀ he']
      exact le_csInf hn fun c hc => (div_le_iff₀ he').mpr ((show limitQ invSq c from hc) m z)
    · have hz := le_antisymm (le_of_not_gt he') (en_nonneg m z)
      simpa only [hz,mul_zero] using hu m z
  exact ⟨⟨hm, fun _ h => csInf_le hbb h⟩, hl _ hm, lt_of_le_of_lt
    (show gammaBest ≤ 1.31814025 from csInf_le hbb hu) (by norm_num)⟩

/-- Extend the *same* bound to infinite sequences by taking their leading sections.
    Both limits are expressed in the original energy and quadratic-form coordinates. -/
theorem infinite_bound {f : ℕ → ℝ} {c V E : ℝ} (h : limitQ f c) (y : ℕ → ℝ)
    (hy : Tendsto (fun n => energy n y) atTop (𝓝 E))
    (hv : Tendsto (fun n => form f n y) atTop (𝓝 V)) : V ≤ c*E :=
  le_of_tendsto_of_tendsto' hv (tendsto_const_nhds.mul hy) (fun n => h n y)

/-- The columnwise cap is a sufficient exclusion, never an existence claim. -/
theorem exclude {f : ℕ → ℝ} {c : ℝ} (h : limitQ f c) (hc : c < 1)
    {V : ℝ} (y : ℕ → ℝ) (hy : Tendsto (fun n => energy n y) atTop (𝓝 1))
    (hv : Tendsto (fun n => form f n y) atTop (𝓝 V)) : V < 1 := by
  have hl := infinite_bound h y hy hv
  rw [mul_one] at hl
  exact hl.trans_lt hc

#print axioms optimal
#print axioms gamma_optimal
#print axioms infinite_bound
#print axioms exclude
end
end Area
