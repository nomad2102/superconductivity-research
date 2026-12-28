import Gap
import OnsetMatrix
import Mathlib.Topology.Instances.Real
import Mathlib.Tactic.Continuity

/- Second-order remainder of the projected branch equations. All identities
   hold also at δ = 0. The displacement is supplied in the scaled variables
   (a,b,c), with v = ξ + δa, t = 1 + δb and q = δc. -/
namespace Onset.Branch
open Gap Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

local notation "V₈" => (Fin 8 → ℝ)
local notation "S₈" => (V₈ × V₈ × ℝ)

/-- Linear coefficient of t*v, retaining its dependence on δ. -/
def offset (ξ : V₈) (δ : ℝ) (s : S₈) (i : Fin 8) :=
  s.1 i + s.2.1 i * (ξ i + δ * s.1 i)

/-- Quadratic coefficient of 1-t after subtracting q*ξ²/2. -/
def normError (ξ : V₈) (δ : ℝ) (s : S₈) (i : Fin 8) :=
  ((s.2.1 i)^2 + s.2.2 * offset ξ δ s i * (2 * ξ i + δ * offset ξ δ s i)) / 2

def slopeRow (x : V₈) (i : Fin 8) :=
  ∑ j, (eisM 1 i j - eisM 0 i j) * x j

def normalRow (r : ℝ) (x : V₈) (i : Fin 8) :=
  Gap.diag eisD (eisB r) i * x i - applyRow (eisB r) x i

def normalSlope (x : V₈) (i : Fin 8) :=
  (∑ j, eisB 1 i j) * x i - applyRow (eisB 1) x i

def rowError (r : ℝ) (ξ : V₈) (δ : ℝ) (s : S₈) (i : Fin 8) :=
  slopeRow (offset ξ δ s) i +
  (ξ i + δ * s.1 i) * (normalRow r (normError ξ δ s) i - normalSlope s.2.1 i) +
  (s.2.2 / 2) * s.1 i * normalRow r (fun j => (ξ j)^2) i

def K (r : ℝ) (ξ z : V₈) (p : ℝ × S₈) : ℝ :=
  ∑ i, z i * rowError r ξ p.1 p.2 i

theorem continuous_K (r : ℝ) (ξ z : V₈) : Continuous (K r ξ z) := by
  have hd : Continuous (fun p : ℝ × S₈ => p.1) := continuous_fst
  have ha (i : Fin 8) : Continuous (fun p : ℝ × S₈ => p.2.1 i) :=
    (continuous_apply i).comp continuous_snd.fst
  have hb (i : Fin 8) : Continuous (fun p : ℝ × S₈ => p.2.2.1 i) :=
    (continuous_apply i).comp continuous_snd.snd.fst
  have hc : Continuous (fun p : ℝ × S₈ => p.2.2.2) := continuous_snd.snd.snd
  have hv (i : Fin 8) : Continuous (fun p : ℝ × S₈ => ξ i + p.1 * p.2.1 i) :=
    continuous_const.add (hd.mul (ha i))
  have hu (i : Fin 8) : Continuous (fun p : ℝ × S₈ => offset ξ p.1 p.2 i) :=
    (ha i).add ((hb i).mul (hv i))
  have he (i : Fin 8) : Continuous (fun p : ℝ × S₈ => normError ξ p.1 p.2 i) :=
    (((hb i).pow 2).add ((hc.mul (hu i)).mul
      (continuous_const.add (hd.mul (hu i))))).div_const 2
  have hn (i : Fin 8) : Continuous (fun p : ℝ × S₈ => normalRow r (normError ξ p.1 p.2) i) := by
    unfold normalRow applyRow
    exact (continuous_const.mul (he i)).sub (continuous_finset_sum _ fun j _ =>
      continuous_const.mul (he j))
  have hs (i : Fin 8) : Continuous (fun p : ℝ × S₈ => normalSlope p.2.2.1 i) := by
    unfold normalSlope applyRow
    exact (continuous_const.mul (hb i)).sub (continuous_finset_sum _ fun j _ =>
      continuous_const.mul (hb j))
  have ht (i : Fin 8) : Continuous (fun p : ℝ × S₈ => slopeRow (offset ξ p.1 p.2) i) := by
    unfold slopeRow
    exact continuous_finset_sum _ fun j _ => continuous_const.mul (hu j)
  unfold K rowError
  exact continuous_finset_sum _ fun i _ => continuous_const.mul
    (((ht i).add ((hv i).mul ((hn i).sub (hs i)))).add
      (((hc.div_const 2).mul (ha i)).mul continuous_const))

private lemma slopeB (r δ : ℝ) (i j : Fin 8) :
    eisB (r + δ) i j = eisB r i j + δ * eisB 1 i j := by
  unfold eisB eisLag
  ring

private lemma slopeM (r δ : ℝ) (i j : Fin 8) :
    eisM (r + δ) i j = eisM r i j + δ * (eisM 1 i j - eisM 0 i j) := by
  have h : (∑ j, eisB (r+δ) i j) =
      (∑ j, eisB r i j) + δ * (∑ j, eisB 1 i j) := by
    simp only [slopeB, sum_add_distrib, mul_sum]
  have h0 : (∑ j, eisB 0 i j) = 0 := by simp [eisB, eisLag]
  simp only [eisM, of_apply, h, h0]
  split_ifs <;> unfold eisA eisLag <;> ring

lemma normalized_offset (ξ : V₈) (δ : ℝ) (s : S₈) (i : Fin 8) :
    (1 + δ*s.2.1 i) * (ξ i + δ*s.1 i) = ξ i + δ * offset ξ δ s i := by
  unfold offset
  ring

lemma norm_expansion {ξ : V₈} {δ : ℝ} {s : S₈}
    (h : ∀ i, (1 + δ*s.2.1 i)^2 * (1 + (δ*s.2.2)*(ξ i + δ*s.1 i)^2) = 1)
    (i : Fin 8) :
    -δ * s.2.1 i = δ * s.2.2 / 2 * (ξ i)^2 + δ^2 * normError ξ δ s i := by
  have he : (1 + δ*s.2.1 i)^2 + (δ*s.2.2)*(ξ i + δ*offset ξ δ s i)^2 = 1 := by
    rw [← normalized_offset, mul_pow]
    linarith only [h i]
  unfold normError
  linarith only [he]

private lemma normal_step (r δ : ℝ) (b : V₈) (i : Fin 8) :
    normalRow (r+δ) (fun j => -δ*b j) i =
      normalRow r (fun j => -δ*b j) i - δ^2 * normalSlope b i := by
  have h : (∑ j, eisB (r+δ) i j) =
      (∑ j, eisB r i j) + δ * (∑ j, eisB 1 i j) := by
    simp only [slopeB, sum_add_distrib, mul_sum]
  have ha : applyRow (eisB (r+δ)) (fun j => -δ*b j) i =
      applyRow (eisB r) (fun j => -δ*b j) i - δ^2 * applyRow (eisB 1) b i := by
    unfold applyRow
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => by rw [slopeB]; ring)
  unfold normalRow normalSlope Gap.diag
  rw [h, ha]
  ring

private lemma normal_split (r u v : ℝ) (x y : V₈) (i : Fin 8) :
    normalRow r (fun j => u*x j + v*y j) i =
      u * normalRow r x i + v * normalRow r y i := by
  have ha : applyRow (eisB r) (fun j => u*x j + v*y j) i =
      u * applyRow (eisB r) x i + v * applyRow (eisB r) y i := by
    unfold applyRow
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  unfold normalRow
  rw [ha]
  ring

private lemma slope_split (r δ : ℝ) (ξ u : V₈) (i : Fin 8) :
    (eisM (r+δ) *ᵥ (fun j => ξ j + δ*u j)) i =
      (eisM r *ᵥ (fun j => ξ j + δ*u j)) i + δ * slopeRow ξ i + δ^2 * slopeRow u i := by
  unfold mulVec dotProduct slopeRow
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun j _ => by dsimp only; rw [slopeM]; ring)

private lemma equation_row (l : ℝ) (v t : V₈) (i : Fin 8)
    (h : (eisD i + applyRow (eisB l) t i) * v i =
      applyRow (eisA l) (fun j => t j * v j) i) :
    0 = (eisM l *ᵥ (fun j => t j * v j)) i +
      v i * normalRow l (fun j => 1-t j) i := by
  have hm : (eisM l *ᵥ (fun j => t j * v j)) i =
      Gap.diag eisD (eisB l) i * (t i * v i) - applyRow (eisA l) (fun j => t j*v j) i := by
    simp [eisM, mulVec, dotProduct, Gap.diag, applyRow, sub_mul, ite_mul, sum_sub_distrib]
  have hb : applyRow (eisB l) (fun j => 1-t j) i =
      (∑ j, eisB l i j) - applyRow (eisB l) t i := by
    simp only [applyRow, mul_sub, mul_one, sum_sub_distrib]
  unfold normalRow
  rw [hm, hb, ← h]
  unfold Gap.diag
  ring

theorem row_expansion {r δ : ℝ} {ξ : V₈} {s : S₈}
    (he : ∀ i, (eisD i + applyRow (eisB (r+δ)) (fun j => 1 + δ*s.2.1 j) i) *
      (ξ i + δ*s.1 i) = applyRow (eisA (r+δ))
        (fun j => (1 + δ*s.2.1 j) * (ξ j + δ*s.1 j)) i)
    (hn : ∀ i, (1 + δ*s.2.1 i)^2 * (1 + (δ*s.2.2)*(ξ i + δ*s.1 i)^2) = 1)
    (i : Fin 8) :
    0 = (eisM r *ᵥ (fun j => ξ j + δ*offset ξ δ s j)) i + δ * slopeRow ξ i +
      (δ*s.2.2) / 2 * ξ i * normalRow r (fun j => (ξ j)^2) i +
      δ^2 * rowError r ξ δ s i := by
  have h := equation_row (r+δ) (fun j => ξ j + δ*s.1 j) (fun j => 1 + δ*s.2.1 j) i (he i)
  have hs : (fun j => 1 - (1 + δ*s.2.1 j)) = (fun j => -δ * s.2.1 j) := by
    funext j
    ring
  rw [funext (normalized_offset ξ δ s), hs, normal_step, slope_split] at h
  rw [funext (norm_expansion hn), normal_split] at h
  unfold rowError
  linarith only [h]

theorem left_null {r : ℝ} {z : V₈} (hz : (eisM r)ᵀ *ᵥ z = 0) (x : V₈) :
    (∑ i, z i * (eisM r *ᵥ x) i) = 0 := by
  unfold mulVec dotProduct
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  have h : (∑ i, eisM r i j * z i) = 0 := congrFun hz j
  rw [show (∑ i, z i * (eisM r i j * x j)) = (∑ i, eisM r i j * z i) * x j by
    rw [sum_mul]
    exact sum_congr rfl (fun i _ => by ring), h, zero_mul]

#print axioms continuous_K
#print axioms row_expansion
#print axioms left_null
end
end Onset.Branch
