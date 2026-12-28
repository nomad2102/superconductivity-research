import LocalBranch
import Strict

/- Article statements using the equations with their normalization built in.
   The last result exhibits one and the same threshold for Theorems 1 and 5. -/
namespace Gap.Article
open Finset Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {ι : Type*} [Fintype ι] {d w g p r ℓ x y : ι → ℝ} {A B : ι → ι → ℝ}

theorem zero_solves (d : ι → ℝ) (A B : ι → ι → ℝ) : solves d A B 0 0 := by
  constructor <;> intro i <;> simp [applyRow]

/-- Theorem 2. The two summands give the Hermitian value on the real
    and imaginary parts after multiplying by the common normalization. -/
theorem directed
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 < g i)
    (hbal : ∀ j, (∑ i, w i * B i j) ≤ w j * diag d B j)
    (hgap : ∀ i, (x i)^2 + (y i)^2 ≤ (g i)^2)
    (h : solves d A B x y) (hne : ¬(x = 0 ∧ y = 0)) :
    energy d w g A B (coord (scale x y) x) + energy d w g A B (coord (scale x y) y) < 0 :=
  strict_residual hd hB hw hg hbal (fun i => (scale_facts x y i).1)
    (fun i => (scale_facts x y i).2.1) (fun i => by rw [add_assoc]; exact (scale_facts x y i).2.2) hgap h.1 h.2 hne

/-- Theorem 3. The distinguished coordinate k can be any index. -/
theorem pivot [DecidableEq ι] {k : ι} {g₀ γ : ℝ}
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i) (hpk : p k = 1) (hrk : r k = 1)
    (hcol : ∀ j, j ≠ k → (∑ i, |A i j| * p i) < diag d B j * p j)
    (hrow : ∀ i, i ≠ k → (∑ j, |A i j| * r j) < (d i + applyRow B ℓ i) * r i)
    (hγ : 1 + g₀^2 ≤ γ)
    (hcost : 0 < diag d B k - pivotCost p r B k -
      γ * ∑ j ∈ univ.erase k, (p j * diag d B j * r j + pivotCost p r B j) * (r j)^2)
    (hdet : 0 ≤ (linearization (diag d B) A).det)
    (hgap : Real.sqrt ((x k)^2 + (y k)^2) ≤ g₀)
    (hℓ : ∀ i, ℓ i ≤ scale x y i) (h : solves d A B x y) : x = 0 ∧ y = 0 := by
  let m := fun i => Real.sqrt ((x i)^2 + (y i)^2)
  have hm (i : ι) : (m i)^2 = (x i)^2 + (y i)^2 := Real.sq_sqrt (by positivity)
  refine single_coordinate (m := m) hd hB hp hr hpk hrk hcol hrow hγ hcost hdet
    hgap hℓ (fun i => (scale_facts x y i).1) (fun i => (scale_facts x y i).2.1)
    (fun _ => Real.sqrt_nonneg _) hm ?_ h.1 h.2
  intro i
  rw [hm]
  exact (scale_facts x y i).2.2

/-- The instance of Lemma 4 needed in the eight-frequency model.
    This conclusion follows from contraction and a scalar sign change. -/
theorem opposite_eight {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 2)
    (hm : (linearization (diag eisD (eisB l)) (eisA l)).det < 0) :
    ∃ u : Fin 8 → ℝ, 0 < u 0 ∧ eight l u 0 ∧ eight l (-u) 0 := by
  rw [det_eq] at hm
  exact above_path hl hu hm (tail_solution hl hu)

/-- Theorems 1 and 5, with explicit existence of a solution at every
    coupling and a characterization of all nearby nonzero solutions. -/
theorem onset_and_branch :
    ∃ a κ C : ℝ, 11562336601/10000000000 < a ∧ a < 11562336602/10000000000 ∧
      (Onset.eisM a).det = 0 ∧ (∀ l, 0 ≤ l → (Onset.eisM l).det = 0 → l = a) ∧
      (∀ l, eight l 0 0) ∧
      (∀ l, 0 ≤ l → l ≤ a → ∀ x y, eight l x y → x = 0 ∧ y = 0) ∧
      (∀ l, a < l → l ≤ 2 → ∃ u : Fin 8 → ℝ, 0 < u 0 ∧ eight l u 0 ∧ eight l (-u) 0) ∧
      144846/100000 < κ ∧ κ < 144847/100000 ∧ 0 < C ∧
      ∀ᶠ l in 𝓝 a, a < l → ∃ u, Local.OneOrbit l u ∧
        |u 0 - κ * Real.sqrt (l-a)| ≤ C * ((l-a) * Real.sqrt (l-a)) := by
  obtain ⟨a,hl,hh,he,hu,hbelow,habove⟩ := finite_onset
  obtain ⟨κ,C,hkl,hku,hc,hb⟩ := Local.local_branch hl hh he
  exact ⟨a,κ,C,hl,hh,he,hu,fun l => zero_solves eisD (eisA l) (eisB l),
    hbelow,habove,hkl,hku,hc,hb⟩

#print axioms zero_solves
#print axioms directed
#print axioms pivot
#print axioms opposite_eight
#print axioms onset_and_branch
end
end Gap.Article
