import BranchRemainderCore
import OnsetBounds
import OnsetChord

/- Projection of the exact row expansion. The left null equation removes
   the linearization at the root for every vector t*v. -/
namespace Onset.Branch
open Gap Finset Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem remainder {r δ : ℝ} {ξ z : Vect} {s : State}
    (hz : (eisM r)ᵀ *ᵥ z = 0)
    (h : G (r+δ) ((ξ, (fun _ => 1), 0) + δ • s) = 0) :
    0 = δ * slopeAt ξ z + (δ * s.2.2) * cubicAt r ξ z + δ^2 * K r ξ z (δ,s) := by
  have h' : G (r+δ)
      ((fun i => ξ i + δ*s.1 i), (fun i => 1 + δ*s.2.1 i), δ*s.2.2) = 0 := by
    change G (r+δ)
      ((fun i => ξ i + δ*s.1 i), (fun i => 1 + δ*s.2.1 i), 0 + δ*s.2.2) = 0 at h
    rwa [zero_add] at h
  obtain ⟨he,hn,_⟩ := (G_zero_iff _ _ _ _).mp h'
  have ha : (∑ i, z i * (δ * slopeRow ξ i)) = δ * slopeAt ξ z := by
    unfold slopeRow slopeAt
    simp only [mul_sum]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
  have hb : (∑ i, z i * ((δ*s.2.2) / 2 * ξ i * normalRow r (fun j => (ξ j)^2) i)) =
      δ*s.2.2 * cubicAt r ξ z := by
    unfold normalRow Gap.diag applyRow cubicAt
    rw [Finset.sum_div, mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  have hk : (∑ i, z i * (δ^2 * rowError r ξ δ s i)) = δ^2 * K r ξ z (δ,s) := by
    unfold K
    rw [mul_sum]
    exact sum_congr rfl (fun i _ => by ring)
  calc
    0 = ∑ i, z i * ((eisM r *ᵥ (fun j => ξ j + δ*offset ξ δ s j)) i + δ * slopeRow ξ i +
          (δ*s.2.2) / 2 * ξ i * normalRow r (fun j => (ξ j)^2) i +
          δ^2 * rowError r ξ δ s i) := by
      symm
      apply sum_eq_zero
      intro i _
      rw [← row_expansion (r := r) (δ := δ) (ξ := ξ) (s := s) he hn i, mul_zero]
    _ = _ := by
      simp only [mul_add, sum_add_distrib]
      rw [left_null hz, zero_add, ha, hb, hk]

#print axioms remainder
end
end Onset.Branch
