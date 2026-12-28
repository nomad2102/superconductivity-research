import Pivot

/- Finite estimates for the opening of the branch. -/
namespace Gap.Pivot
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι : Type*} [Fintype ι] {d r ℓ x y t D : ι → ℝ}
  {A B : ι → ι → ℝ} {k : ι}

lemma combine
    (hx : ∀ i, (d i + applyRow B t i) * x i = applyRow A (fun j => t j * x j) i)
    (hy : ∀ i, (d i + applyRow B t i) * y i = applyRow A (fun j => t j * y j) i)
    (a b : ℝ) (i : ι) :
    (d i + applyRow B t i) * (a * x i + b * y i) =
      applyRow A (fun j => t j * (a * x j + b * y j)) i := by
  calc
    _ = a * ((d i + applyRow B t i) * x i) +
        b * ((d i + applyRow B t i) * y i) := by ring
    _ = _ := by
      rw [hx, hy]
      unfold applyRow
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring

/-- All entries are collinear in the complex plane. The linear combination
    orthogonal to the distinguished entry vanishes by the row comparison. -/
theorem common_phase (hB : ∀ i j, 0 ≤ B i j)
    (hr : ∀ i, 0 < r i) (hrk : r k = 1)
    (hrow : ∀ i, i ≠ k → (∑ j, |A i j| * r j) < (d i + applyRow B ℓ i) * r i)
    (hℓ : ∀ i, ℓ i ≤ t i) (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1)
    (hx : ∀ i, (d i + applyRow B t i) * x i = applyRow A (fun j => t j * x j) i)
    (hy : ∀ i, (d i + applyRow B t i) * y i = applyRow A (fun j => t j * y j) i)
    (i : ι) : x k * y i = y k * x i := by
  have h := component (a := fun j => x k * y j + -y k * x j) hB hr hrk hrow
    hℓ ht ht1 (combine hy hx (x k) (-y k)) i
  rw [show x k * y k + -y k * x k = 0 by ring, abs_zero, mul_zero, abs_nonpos_iff] at h
  linarith only [h]

/-- Multiplication by c - i s preserves the equation and absolute values,
    makes the distinguished entry positive and kills every imaginary part. -/
theorem rotate_real {m : ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (hr : ∀ i, 0 < r i) (hrk : r k = 1)
    (hrow : ∀ i, i ≠ k → (∑ j, |A i j| * r j) < (d i + applyRow B ℓ i) * r i)
    (hℓ : ∀ i, ℓ i ≤ t i) (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1)
    (hx : ∀ i, (d i + applyRow B t i) * x i = applyRow A (fun j => t j * x j) i)
    (hy : ∀ i, (d i + applyRow B t i) * y i = applyRow A (fun j => t j * y j) i)
    (hm : 0 ≤ m) (hm2 : m^2 = (x k)^2 + (y k)^2) (hne : x ≠ 0 ∨ y ≠ 0) :
    0 < m ∧ ∃ c s : ℝ, ∃ v : ι → ℝ, c^2 + s^2 = 1 ∧ v k = m ∧
      (∀ i, c * y i - s * x i = 0) ∧ (∀ i, v i = c * x i + s * y i) ∧
      (∀ i, (v i)^2 = (x i)^2 + (y i)^2) ∧
      ∀ i, (d i + applyRow B t i) * v i = applyRow A (fun j => t j * v j) i := by
  have hmpos : 0 < m := by
    apply hm.lt_of_ne
    intro hzero
    rw [← hzero] at hm2
    rcases hne with hx' | hy'
    · apply hx'
      funext i
      have hxk : x k = 0 := by nlinarith only [hm2, sq_nonneg (y k)]
      simpa only [hxk, abs_zero, mul_zero, abs_nonpos_iff] using
        component hB hr hrk hrow hℓ ht ht1 hx i
    · apply hy'
      funext i
      have hyk : y k = 0 := by nlinarith only [hm2, sq_nonneg (x k)]
      simpa only [hyk, abs_zero, mul_zero, abs_nonpos_iff] using
        component hB hr hrk hrow hℓ ht ht1 hy i
  let c := x k / m
  let s := y k / m
  have hcs : c^2 + s^2 = 1 := by
    dsimp only [c, s]
    rw [div_pow, div_pow, ← add_div, ← hm2, div_self (pow_ne_zero 2 hmpos.ne')]
  have him (i : ι) : c * y i - s * x i = 0 := by
    dsimp only [c, s]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, common_phase hB hr hrk hrow hℓ ht ht1 hx hy,
      sub_self]
  refine ⟨hmpos, c, s, fun i => c * x i + s * y i, hcs, ?_, him, fun _ => rfl, ?_,
    combine hx hy c s⟩
  · dsimp only [c, s]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq, ← hm2,
      div_eq_iff hmpos.ne', sq]
  · intro i
    calc
      _ = (c^2 + s^2) * ((x i)^2 + (y i)^2) - (c * y i - s * x i)^2 := by ring
      _ = _ := by rw [hcs, him, one_mul, zero_pow (by decide), sub_zero]

variable [DecidableEq ι] {ε : ℝ}

/-- A weighted residual certificate for a normalized tail solve. The row
    allowance omits the fixed coordinate. This applies to either A or Aᵀ. -/
theorem tail_error
    (hr : ∀ i, 0 < r i) (hε : 0 < ε) (hk : x k = y k)
    (hx : ∀ i, i ≠ k → D i * x i = applyRow A x i)
    (hy : ∀ i, i ≠ k → |D i * y i - applyRow A y i| <
      ε * (D i * r i - ∑ j ∈ univ.erase k, |A i j| * r j))
    (j : ι) : |x j - y j| < ε * r j := by
  let e := fun i => x i - y i
  have hek : e k = 0 := sub_eq_zero.mpr hk
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun l => |e l| / r l) ⟨k, mem_univ _⟩
  let c := |e i| / r i
  have hsup (l : ι) : |e l| ≤ c * r l := (div_le_iff₀ (hr l)).mp (hi l (mem_univ _))
  refine (hsup j).trans_lt (mul_lt_mul_of_pos_right ?_ (hr j))
  by_contra! hc
  have hne : i ≠ k := by
    intro he
    have hc' := hε.trans_le hc
    simp [c, he, hek] at hc'
  let S := ∑ l ∈ univ.erase k, |A i l| * r l
  let R := D i * y i - applyRow A y i
  have hR : |R| < ε * (D i * r i - S) := hy i hne
  have hslack : 0 < D i * r i - S :=
    pos_of_mul_pos_right ((abs_nonneg _).trans_lt hR) hε.le
  have hrow : |applyRow A e i| ≤ c * S := by
    have htail : (∑ l ∈ univ.erase k, A i l * e l) = applyRow A e i := by
      have ha := sum_erase_add univ (fun l => A i l * e l) (mem_univ k)
      dsimp only at ha
      rw [hek, mul_zero, add_zero] at ha
      exact ha
    rw [← htail]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    dsimp only [S]
    rw [mul_sum]
    apply sum_le_sum
    intro l _
    rw [abs_mul, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (hsup l) (abs_nonneg _)
  have heq : D i * e i = applyRow A e i - R := by
    have hdiff : applyRow A e i = applyRow A x i - applyRow A y i := by
      unfold applyRow
      dsimp only [e]
      simp_rw [mul_sub, sum_sub_distrib]
    rw [hdiff, ← hx i hne]
    dsimp only [e, R]
    ring
  have hi' : c * r i = |e i| := div_mul_cancel₀ _ (hr i).ne'
  apply lt_irrefl (D i * |e i|)
  calc
    _ ≤ |D i| * |e i| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ = |applyRow A e i - R| := by rw [← abs_mul, heq]
    _ ≤ |applyRow A e i| + |R| := abs_sub _ _
    _ < c * S + ε * (D i * r i - S) := add_lt_add_of_le_of_lt hrow hR
    _ ≤ c * S + c * (D i * r i - S) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hc hslack.le)
    _ = D i * (c * r i) := by ring
    _ = _ := by rw [hi']

/-- Transfer a quadratic error in q = x² to a three-halves power error in
    the positive branch. Here ρ is the square root of δ = λ - λ*. -/
lemma sqrt_remainder {x κ δ ρ C : ℝ}
    (hx : 0 ≤ x) (hκ : 0 < κ) (hρ : 0 < ρ) (hsq : ρ^2 = δ)
    (herr : |x^2 - κ^2 * δ| ≤ C * δ^2) :
    |x - κ * ρ| ≤ (C / κ) * (δ * ρ) := by
  apply (mul_le_mul_iff_of_pos_right (mul_pos hκ hρ)).mp
  calc
    _ ≤ |x - κ * ρ| * (x + κ * ρ) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hx) (abs_nonneg _)
    _ = |x^2 - κ^2 * δ| := by
      rw [← abs_of_nonneg (add_nonneg hx (mul_pos hκ hρ).le), ← abs_mul, ← hsq]
      congr 1
      ring
    _ ≤ C * δ^2 := herr
    _ = _ := by rw [← hsq]; field_simp; ring

/-- The rounded intervals printed for the slope and cubic term alone are
    too wide for the amplitude. Use outward bounds with eight decimal places
    on the two interval products before taking the square root. -/
lemma amplitude_bounds {a b κ : ℝ}
    (ha : -191489473 / 100000000 ≤ a ∧ a ≤ -191489021 / 100000000)
    (hb : 91270387 / 100000000 ≤ b ∧ b ≤ 91270408 / 100000000)
    (hκ : 0 ≤ κ) (heq : b * κ^2 = -a) :
    (-191490 / 100000 < a ∧ a < -191488 / 100000) ∧
    (91270 / 100000 < b ∧ b < 91271 / 100000) ∧
    (144846 / 100000 < κ ∧ κ < 144847 / 100000) := by
  have hbpos : 0 < b := by linarith only [hb.1]
  have hl : (144846 / 100000 : ℝ)^2 < κ^2 := by
    apply (mul_lt_mul_iff_of_pos_left hbpos).mp
    rw [heq]
    linarith only [ha.2, hb.2]
  have hu : κ^2 < (144847 / 100000 : ℝ)^2 := by
    apply (mul_lt_mul_iff_of_pos_left hbpos).mp
    rw [heq]
    linarith only [ha.1, hb.1]
  refine ⟨⟨by linarith only [ha.1], by linarith only [ha.2]⟩,
    ⟨by linarith only [hb.1], by linarith only [hb.2]⟩, ?_, ?_⟩
  · by_contra! h
    exact hl.not_le (pow_le_pow_left hκ h 2)
  · by_contra! h
    exact hu.not_le (pow_le_pow_left (by positivity) h 2)

#print axioms common_phase
#print axioms rotate_real
#print axioms tail_error
#print axioms sqrt_remainder
#print axioms amplitude_bounds

end
end Gap.Pivot
