import OnsetMatrix

/- The determinant's ordinary coefficients change sign only once, at
   degree 3. Thus a single application of the sign lemma covers the
   whole half-line, including the initial interval [0,1.13]. -/
namespace Onset
open Finset
noncomputable section
set_option autoImplicit false

def homogeneous (n : ℕ) (c : ℕ → ℤ) (a b : ℤ) : ℤ :=
  sumTo (fun i => c i * a^i * b^(n-i)) (n+1)

theorem homogeneous_eval (n : ℕ) (c : ℕ → ℤ) (a b : ℤ) (hb : (b : ℝ) ≠ 0) :
    powers n (fun i => (c i : ℝ)) (a / (b : ℝ)) * (b : ℝ)^n =
    (homogeneous n c a b : ℝ) := by
  unfold powers homogeneous
  rw [sum_mul, sumTo_eq, Int.cast_sum]
  apply sum_congr rfl
  intro i hi
  have he : (b : ℝ)^n = (b : ℝ)^i * (b : ℝ)^(n-i) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hi))]
  rw [he, div_pow, ← mul_assoc, mul_assoc (c i : ℝ) (_ / _) _,
    div_mul_cancel₀ _ (pow_ne_zero _ hb)]
  simp only [Int.cast_mul, Int.cast_pow]

theorem bracket :
    0 < powers 8 (fun i => (coeff i : ℝ)) (11562336601 / 10000000000) ∧
    powers 8 (fun i => (coeff i : ℝ)) (11562336602 / 10000000000) < 0 := by
  have hl : 0 < homogeneous 8 coeff 11562336601 10000000000 := by decide
  have hu : homogeneous 8 coeff 11562336602 10000000000 < 0 := by decide
  have hl' := homogeneous_eval 8 coeff 11562336601 10000000000 (by norm_num)
  have hu' := homogeneous_eval 8 coeff 11562336602 10000000000 (by norm_num)
  push_cast at hl' hu'
  constructor
  · apply lt_of_mul_lt_mul_right _ (by positivity : (0 : ℝ) ≤ 10000000000^8)
    rw [zero_mul, hl']
    exact_mod_cast hl
  · apply lt_of_mul_lt_mul_right _ (by positivity : (0 : ℝ) ≤ 10000000000^8)
    rw [zero_mul, hu']
    exact_mod_cast hu

theorem eight_onset :
    ∃ r : ℝ, 11562336601 / 10000000000 < r ∧ r < 11562336602 / 10000000000 ∧
      (eisM r).det = 0 ∧ (∀ x, 0 ≤ x → x < r → 0 < (eisM x).det) ∧
      (∀ x, r < x → (eisM x).det < 0) := by
  have hp : ∀ i : Fin 9, i.val < 3 → 0 < coeff i := by decide
  have hn : ∀ i : Fin 9, 3 ≤ i.val → coeff i < 0 := by decide
  have hpos : ∀ i, i < 3 → 0 < (coeff i : ℝ) := by
    intro i hi
    exact_mod_cast hp ⟨i, by omega⟩ hi
  have hneg : ∀ i, 3 ≤ i → i ≤ 8 → (coeff i : ℝ) < 0 := by
    intro i hi hi'
    exact_mod_cast hn ⟨i, by omega⟩ hi
  obtain ⟨r, hl, hu, hr, hL, hU⟩ :=
    one_change_root (n := 8) (m := 3) (by decide) (by decide) hpos hneg (by norm_num) (by norm_num)
      bracket.1 bracket.2
  have hs : 0 < (scale : ℝ)^8 := by norm_num [scale]
  refine ⟨r, hl, hu, ?_, ?_, ?_⟩
  · rw [← determinant_formula] at hr
    exact (mul_eq_zero.mp hr).resolve_left hs.ne'
  · intro x hx hxr
    apply lt_of_mul_lt_mul_left _ hs.le
    rw [mul_zero, determinant_formula]
    exact hL x hx hxr
  · intro x hrx
    apply lt_of_mul_lt_mul_left _ hs.le
    rw [mul_zero, determinant_formula]
    exact hU x hrx

theorem eight_unique : ∃! r : ℝ, r ∈ Set.Icc (0 : ℝ) 2 ∧ (eisM r).det = 0 := by
  obtain ⟨r, hl, hu, hr, hL, hU⟩ := eight_onset
  refine ⟨r, ⟨⟨(lt_trans (by norm_num) hl).le, (lt_trans hu (by norm_num)).le⟩,hr⟩, ?_⟩
  rintro x ⟨hx, hdet⟩
  rcases lt_trichotomy x r with h | h | h
  · exact False.elim ((hL x hx.1 h).ne' hdet)
  · exact h
  · exact False.elim ((hU x h).ne hdet)

#print axioms bracket
#print axioms eight_onset
#print axioms eight_unique
end
end Onset
