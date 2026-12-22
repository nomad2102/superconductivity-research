import AreaHead
import AreaCover
import AreaTail
import AreaDominated
import AreaFar
import AreaData

namespace Area
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

lemma asEnvelope {v : Witness} {A B C : ℕ} (h : valid v A B C = true) :
    envelope (transfer A B C) (cap v.K) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hN,hw⟩,hC⟩,hs⟩ := h
  obtain ⟨hp,hm⟩ := wr_pos_min hw hs
  have ht (j : ℕ) (_ : 0 < j) : 0 ≤ transfer A B C j := by unfold transfer; positivity
  have hdec (j : ℕ) (hj : 0 < j) : transfer A B C (j+1) ≤ transfer A B C j := by
    unfold transfer
    apply div_le_div_of_nonneg_left (by positivity)
    · exact_mod_cast denom_pos hC B j hj
    · unfold denom
      gcongr
      omega
  have hcap (j : ℕ) (hj : 0 < j) : transfer A B C j ≤ ((A:ℝ)/C)/(j:ℝ)^2 := by
    rw [show ((A:ℝ)/C)/(j:ℝ)^2 = (A:ℝ)/(C*(j:ℝ)^2) by ring]
    unfold transfer denom
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_add_of_nonneg_left (by positivity))
  intro f hf hf'
  apply finiteDominated hf hf' hdec hp hm (wr_flat v) (wr_convex hs)
  intro i hi J hJ
  exact (rowTail ht hcap hp (wr_flat v) hN hi hJ (by positivity)).trans
    (head_rem v hC hN i (hp i) (through_get hs hi))

lemma node (v : Witness) (X : ℕ) (h : atGrid v X = true) :
    envelope (line (pt X)) (cap v.K) := by
  have e : line (pt X) = transfer (X*grid) (X^2) (grid^2) := by
    funext j
    simp only [line,pt,transfer,denom,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    have hg : (grid:ℝ) ≠ 0 := by norm_num [grid]
    rw [show ((X:ℝ)/grid)^2 + (j:ℝ)^2 =
        ((X:ℝ)^2 + (grid:ℝ)^2 * (j:ℝ)^2)/(grid:ℝ)^2 by field_simp; ring]
    rw [div_div_eq_mul_div, show ((X:ℝ)/grid)*(grid:ℝ)^2 = (X:ℝ)*grid by field_simp; ring]
  rw [e]
  exact asEnvelope h

lemma spectrum {x : ℝ} (hx : 0 ≤ x)
    (h : panel.ok 0 (16*grid) = true) : envelope (line x) 0.725293212 := by
  rcases le_total x 16 with h16|h16
  · exact glue node panel x h (by simpa [pt] using hx) (by norm_num [pt,grid];exact h16)
  exact fun _ hf hu n y => far h16 hf hu n y

def invSq (j : ℕ) : ℝ := 1/(j:ℝ)^2
theorem area_uniform {x : ℝ} (hx : 0 ≤ x) : envelope (line x) 0.725293212 :=
  spectrum hx panel_pass

theorem gamma_uniform : envelope invSq 1.31814025 := by
  have h := asEnvelope gamma_pass
  have he : transfer 1 0 1 = invSq := by funext j; simp [transfer,denom,invSq]
  have hv : cap gv.K = 1.31814025 := by
    change (1415342316322816000 : ℝ)/(scale:ℝ) = _
    norm_num [scale]
  rw [he,hv] at h
  exact h

#print axioms asEnvelope
#print axioms spectrum
#print axioms area_uniform
#print axioms gamma_uniform
end
end Area
