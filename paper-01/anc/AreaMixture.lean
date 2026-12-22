import AreaError
import Mathlib.MeasureTheory.Integral.Bochner

namespace Area
open Finset MeasureTheory
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {α : Type*} [MeasurableSpace α]

/- Store integrability alongside the value so finite sums need no uniform bound. -/
private def HasValue (μ : Measure α) (g : α → ℝ) (z : ℝ) : Prop :=
  Integrable g μ ∧ (∫ a, g a ∂μ) = z

namespace HasValue
variable {μ : Measure α} {g k : α → ℝ} {x z : ℝ}

private lemma plus (hg : HasValue μ g x) (hk : HasValue μ k z) :
    HasValue μ (fun a => g a + k a) (x + z) :=
  ⟨hg.1.add hk.1, by rw [integral_add hg.1 hk.1, hg.2, hk.2]⟩

private lemma minus (hg : HasValue μ g x) (hk : HasValue μ k z) :
    HasValue μ (fun a => g a - k a) (x - z) :=
  ⟨hg.1.sub hk.1, by rw [integral_sub hg.1 hk.1, hg.2, hk.2]⟩

private lemma left (c : ℝ) (hg : HasValue μ g x) :
    HasValue μ (fun a => c * g a) (c * x) :=
  ⟨hg.1.const_mul c, by rw [integral_mul_left, hg.2]⟩

private lemma right (hg : HasValue μ g x) (c : ℝ) :
    HasValue μ (fun a => g a * c) (x * c) :=
  ⟨hg.1.mul_const c, by rw [integral_mul_right, hg.2]⟩

private lemma zero (μ : Measure α) : HasValue μ (fun _ => 0) 0 :=
  ⟨integrable_zero _ _ _, by simp⟩

private lemma total {v : ℕ → α → ℝ} {w : ℕ → ℝ}
    (n : ℕ) (h : ∀ i, HasValue μ (v i) (w i)) :
    HasValue μ (fun a => ∑ i ∈ range n, v i a) (∑ i ∈ range n, w i) := by
  induction n with
  | zero => simpa using zero μ
  | succ n ih =>
    simp only [sum_range_succ]
    exact plus ih (h n)

end HasValue

theorem integral_form (μ : Measure α) (f : α → ℕ → ℝ)
    (hf : ∀ j, 0 < j → Integrable (fun a => f a j) μ) (n : ℕ) (y : ℕ → ℝ) :
    Integrable (fun a => form (f a) n y) μ ∧
    (∫ a, form (f a) n y ∂μ) = form (fun j => ∫ a, f a j ∂μ) n y := by
  let F := fun j => ∫ a, f a j ∂μ
  have hF (j : ℕ) (hj : 0 < j) : HasValue μ (fun a => f a j) (F j) := ⟨hf j hj, rfl⟩
  have he (i m : ℕ) : HasValue μ (fun a => entry (f a) i m) (entry F i m) := by
    unfold entry
    refine HasValue.plus ?_ (hF (i+m+1) (by omega))
    split_ifs
    · exact hF (m-i) (by omega)
    · exact hF (i-m) (by omega)
    · exact HasValue.zero μ
  have hl (i : ℕ) : HasValue μ (fun a => loss (f a) i) (loss F i) :=
    HasValue.left 2 (HasValue.total i (fun k => hF (k+1) (Nat.succ_pos k)))
  exact HasValue.minus
    (HasValue.total n (fun i => HasValue.total n (fun m =>
      HasValue.right (HasValue.right (he i m) (y i)) (y m))))
    (HasValue.total n (fun i => HasValue.right (hl i) (y i ^ 2)))

theorem mixture (μ : Measure α) (f : α → ℕ → ℝ) (c : α → ℝ)
    (hf : ∀ j, 0 < j → Integrable (fun a => f a j) μ) (hc : Integrable c μ)
    (h : ∀ᵐ a ∂μ, ∀ (n : ℕ) (y : ℕ → ℝ), form (f a) n y ≤ c a * energy n y)
    (n : ℕ) (y : ℕ → ℝ) :
    form (fun j => ∫ a, f a j ∂μ) n y ≤ (∫ a, c a ∂μ) * energy n y := by
  obtain ⟨hint, heq⟩ := integral_form μ f hf n y
  rw [← heq, ← integral_mul_right]
  exact integral_mono_ae hint (hc.mul_const _) (h.mono fun _ ha => ha n y)

theorem finite_mixture {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (c : ι → ℝ)
    (h : ∀ a ∈ s, ∀ (n : ℕ) (y : ℕ → ℝ), form (f a) n y ≤ c a * energy n y)
    (n : ℕ) (y : ℕ → ℝ) :
    form (fun j => ∑ a ∈ s, f a j) n y ≤ (∑ a ∈ s, c a) * energy n y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [form, entry, loss]
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    have heq := form_lcomb (f a) (fun j => ∑ b ∈ s, f b j) 1 1 n y
    simp only [one_mul] at heq
    rw [heq, add_mul]
    exact add_le_add (h a (mem_insert_self _ _) n y)
      (ih fun b hb => h b (mem_insert_of_mem hb))

#print axioms integral_form
#print axioms mixture
#print axioms finite_mixture
end
end Area
