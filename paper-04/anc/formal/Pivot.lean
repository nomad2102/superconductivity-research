import Gap

/- The single-coordinate exclusion criterion.  The components x and y
   represent a complex vector, with a common real normalization t. -/
namespace Gap
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι : Type*} [Fintype ι]
    {d p r z ℓ x y m t : ι → ℝ} {A B : ι → ι → ℝ} {k : ι} {g γ α : ℝ}

def pivotCost (p r : ι → ℝ) (B : ι → ι → ℝ) (j : ι) : ℝ :=
  ∑ i, p i * r i * B i j

namespace Pivot

/-- Strict comparison away from k forces the largest weighted entry to
    be attained at k. The argument also covers the zero vector. -/
lemma maximum {D a v : ι → ℝ} {K : ι → ι → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hv : ∀ i, 0 < v i) (hvk : v k = 1)
    (hstrict : ∀ i, i ≠ k → (∑ j, K i j * v j) < D i * v i)
    (hcomp : ∀ i, i ≠ k → D i * |a i| ≤ ∑ j, K i j * |a j|) (j : ι) :
    |a j| ≤ v j * |a k| := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun l => |a l| / v l) ⟨k, mem_univ _⟩
  let c := |a i| / v i
  have hsup (l : ι) : |a l| ≤ v l * c := by
    rw [mul_comm]
    exact (div_le_iff₀ (hv l)).mp (hi l (mem_univ _))
  refine (hsup j).trans (mul_le_mul_of_nonneg_left ?_ (hv j).le)
  by_cases heq : i = k
  · simp [c, heq, hvk]
  by_contra! h
  have hc := (abs_nonneg _).trans_lt h
  have hi' : v i * c = |a i| := by rw [mul_comm]; exact div_mul_cancel₀ _ (hv i).ne'
  apply (lt_irrefl (D i * |a i|))
  calc
    _ ≤ ∑ l, K i l * |a l| := hcomp i heq
    _ ≤ ∑ l, K i l * (v l * c) := sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left (hsup l) (hK i l)
    _ = (∑ l, K i l * v l) * c := by simp_rw [← mul_assoc, sum_mul]
    _ < D i * v i * c := mul_lt_mul_of_pos_right (hstrict i heq) hc
    _ = _ := by rw [mul_assoc, hi']

lemma component {a : ι → ℝ} (hB : ∀ i j, 0 ≤ B i j)
    (hr : ∀ i, 0 < r i) (hrk : r k = 1)
    (hrow : ∀ i, i ≠ k → (∑ j, |A i j| * r j) < (d i + applyRow B ℓ i) * r i)
    (hℓ : ∀ i, ℓ i ≤ t i) (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1)
    (ha : ∀ i, (d i + applyRow B t i) * a i = applyRow A (fun j => t j * a j) i)
    (i : ι) : |a i| ≤ r i * |a k| := by
  refine maximum (D := fun l => d l + applyRow B ℓ l) (K := fun l j => |A l j|)
    (fun _ _ => abs_nonneg _) hr hrk hrow ?_ i
  intro l _
  have hmass : d l + applyRow B ℓ l ≤ d l + applyRow B t l :=
    add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hℓ j) (hB l j))
  calc
    _ ≤ |d l + applyRow B t l| * |a l| :=
      mul_le_mul_of_nonneg_right (hmass.trans (le_abs_self _)) (abs_nonneg _)
    _ = |applyRow A (fun j => t j * a j) l| := by rw [← abs_mul, ha]
    _ ≤ ∑ j, |A l j * (t j * a j)| := abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      rw [abs_mul, abs_mul, abs_of_pos (ht j)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (ht1 j))
        (abs_nonneg _)

/-- The column hypothesis bounds the left vector independently of α. -/
lemma left_bound [DecidableEq ι] (hp : ∀ i, 0 < p i) (hpk : p k = 1)
    (hcol : ∀ j, j ≠ k → (∑ i, |A i j| * p i) < diag d B j * p j)
    (hzk : z k = 1)
    (hz : ∀ j, diag d B j * z j - ∑ i, z i * A i j = if j = k then α else 0)
    (j : ι) : |z j| ≤ p j := by
  have hc (l : ι) (hne : l ≠ k) : diag d B l * |z l| ≤ ∑ i, |A i l| * |z i| := by
    have he := hz l
    rw [if_neg hne, sub_eq_zero] at he
    calc
      _ ≤ |diag d B l| * |z l| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      _ = |∑ i, z i * A i l| := by rw [← abs_mul, he]
      _ ≤ ∑ i, |z i * A i l| := abs_sum_le_sum_abs _ _
      _ = _ := by simp_rw [abs_mul, mul_comm (|z _|)]
  simpa only [hzk, abs_one, mul_one] using
    maximum (D := diag d B) (K := fun l i => |A i l|) (a := z)
      (fun _ _ => abs_nonneg _) hp hpk hcol hc j

/-- Polynomial versions of both estimates for 1 - t. -/
lemma deficit {t m : ℝ} (ht : 0 < t) (hu : t^2 * (1 + m^2) = 1) :
    2 * (1 - t) ≤ m^2 ∧ m^2 ≤ 2 * (1 + m^2) * (1 - t) := by
  constructor
  · apply (mul_le_mul_iff_of_pos_left (pow_pos ht 2)).mp
    have h := mul_nonneg (sq_nonneg (1 - t)) (show 0 ≤ 1 + 2*t by positivity)
    linarith only [h, hu]
  · have h := mul_nonneg (sq_nonneg (1 - t)) (show 0 ≤ 1 + m^2 by positivity)
    linarith only [h, hu]

omit [Fintype ι] in
lemma deficit_bound (hg : m k ≤ g) (hm : ∀ i, 0 ≤ m i) (hγ : 1 + g^2 ≤ γ)
    (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1)
    (hunit : ∀ i, (t i)^2 * (1 + (m i)^2) = 1)
    (hm2 : ∀ i, (m i)^2 = (x i)^2 + (y i)^2)
    (hx : ∀ i, |x i| ≤ r i * |x k|) (hy : ∀ i, |y i| ≤ r i * |y k|) (j : ι) :
    1 - t j ≤ γ * (r j)^2 * (1 - t k) := by
  have hsq : (m j)^2 ≤ (r j)^2 * (m k)^2 := by
    have h := add_le_add (pow_le_pow_left (abs_nonneg _) (hx j) 2)
      (pow_le_pow_left (abs_nonneg _) (hy j) 2)
    rw [hm2, hm2, mul_add]
    simpa only [sq_abs, mul_pow] using h
  have hG : 1 + (m k)^2 ≤ γ :=
    (add_le_add le_rfl (pow_le_pow_left (hm k) hg 2)).trans hγ
  have h : (m k)^2 ≤ 2 * γ * (1 - t k) :=
    (deficit (ht k) (hunit k)).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hG (by positivity)) (sub_nonneg.mpr (ht1 k)))
  have hh := ((deficit (ht j) (hunit j)).1.trans hsq).trans
    (mul_le_mul_of_nonneg_left h (sq_nonneg (r j)))
  linarith only [hh]

variable [DecidableEq ι]

/-- Left multiplication by z reduces the entire linear term to coordinate k. -/
lemma pairing
    (hz : ∀ j, diag d B j * z j - ∑ i, z i * A i j = if j = k then α else 0)
    (u : ι → ℝ) : (∑ i, z i * residual d A B u i) = α * u k := by
  have hA : (∑ i, z i * applyRow A u i) = ∑ j, (∑ i, z i * A i j) * u j := by
    unfold applyRow
    simp_rw [mul_sum, ← mul_assoc, sum_mul]
    rw [sum_comm]
  unfold residual
  simp_rw [mul_sub, sum_sub_distrib]
  rw [hA, ← sum_sub_distrib]
  calc
    _ = ∑ j, (if j = k then α else 0) * u j := by
      apply sum_congr rfl
      intro j _
      rw [← hz, sub_mul]
      ring
    _ = _ := by simp [ite_mul]

/-- Pair the fixed point equation with z, retaining both contributions of
    the normalization deficit s = 1 - t. -/
lemma identity {v : ι → ℝ}
    (hz : ∀ j, diag d B j * z j - ∑ i, z i * A i j = if j = k then α else 0)
    (hvk : v k = 1)
    (hv : ∀ i, (d i + applyRow B t i) * v i = applyRow A (fun j => t j * v j) i) :
    α * t k = (∑ i, z i * v i * applyRow B (fun j => 1 - t j) i) -
      ∑ i, z i * v i * diag d B i * (1 - t i) := by
  have hpair := pairing hz (fun j => t j * v j)
  rw [hvk, mul_one] at hpair
  rw [← hpair, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [residual, ← hv]
  unfold applyRow diag
  simp_rw [mul_sub, mul_one, sum_sub_distrib]
  ring

omit [DecidableEq ι] in
lemma convolution {v s : ι → ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hs : ∀ j, 0 ≤ s j)
    (hb : ∀ i, |z i * v i| ≤ p i * r i) :
    (∑ i, z i * v i * applyRow B s i) ≤ ∑ j, pivotCost p r B j * s j := by
  calc
    _ ≤ ∑ i, p i * r i * applyRow B s i := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (hb i))
        (sum_nonneg fun j _ => mul_nonneg (hB i j) (hs j))
    _ = _ := by
      unfold applyRow pivotCost
      simp_rw [mul_sum, ← mul_assoc, sum_mul]
      rw [sum_comm]

lemma estimate {s v : ι → ℝ}
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (hzk : z k = 1) (hvk : v k = 1)
    (hb : ∀ i, |z i * v i| ≤ p i * r i)
    (hs : ∀ j, 0 ≤ s j) (hbnd : ∀ j, s j ≤ γ * (r j)^2 * s k) :
    (∑ i, z i * v i * applyRow B s i) - (∑ i, z i * v i * diag d B i * s i) ≤
      -(diag d B k - pivotCost p r B k -
        γ * ∑ j ∈ univ.erase k, (p j * diag d B j * r j + pivotCost p r B j) * (r j)^2) *
        s k := by
  let f := fun j => (p j * diag d B j * r j + pivotCost p r B j) * (r j)^2
  let e := fun j => pivotCost p r B j * s j - z j * v j * diag d B j * s j
  have htail (j : ι) : e j ≤ f j * (γ * s k) := by
    have hp (i : ι) : 0 ≤ p i * r i := (abs_nonneg _).trans (hb i)
    have hc : 0 ≤ pivotCost p r B j :=
      sum_nonneg fun i _ => mul_nonneg (hp i) (hB i j)
    have hD := (diag_pos hd hB j).le
    have hprod : 0 ≤ p j * diag d B j * r j := by
      rw [mul_right_comm]
      exact mul_nonneg (hp j) hD
    have hl := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (abs_le.mp (hb j)).1 hD) (hs j)
    calc
      e j ≤ (p j * diag d B j * r j + pivotCost p r B j) * s j := by
        dsimp only [e]
        linarith only [hl]
      _ ≤ (p j * diag d B j * r j + pivotCost p r B j) * (γ * (r j)^2 * s k) :=
        mul_le_mul_of_nonneg_left (hbnd j) (add_nonneg hprod hc)
      _ = _ := by dsimp only [f]; ring
  refine (sub_le_sub (convolution hB hs hb) le_rfl).trans ?_
  rw [← sum_sub_distrib]
  calc
    _ = (∑ j ∈ univ.erase k, e j) + e k := (sum_erase_add _ e (mem_univ k)).symm
    _ ≤ (∑ j ∈ univ.erase k, f j * (γ * s k)) + e k :=
      add_le_add (sum_le_sum fun j _ => htail j) le_rfl
    _ = _ := by
      rw [← sum_mul]
      dsimp only [e, f]
      rw [hzk, hvk]
      ring

omit [DecidableEq ι] in
/-- Normalize one nonzero real component. Its sign is immaterial. -/
lemma normalize {a : ι → ℝ} (hka : a k ≠ 0)
    (hb : ∀ i, |a i| ≤ r i * |a k|)
    (ha : ∀ i, (d i + applyRow B t i) * a i = applyRow A (fun j => t j * a j) i) :
    ∃ v : ι → ℝ, v k = 1 ∧ (∀ i, |v i| ≤ r i) ∧
      ∀ i, (d i + applyRow B t i) * v i = applyRow A (fun j => t j * v j) i := by
  refine ⟨fun i => a i / a k, div_self hka, ?_, ?_⟩
  · intro i
    rw [abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hka)).mpr (hb i)
  · intro i
    rw [← mul_div_assoc, ha]
    unfold applyRow
    simp_rw [← mul_div_assoc, sum_div]

end Pivot

/-- Single-coordinate exclusion for the complex gap equation, in real
    coordinates. The left certificate supplies the linear elimination step.
    A zero value of α, as at a singular endpoint, is allowed. -/
theorem pivot_exclusion [DecidableEq ι]
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i) (hpk : p k = 1) (hrk : r k = 1)
    (hcol : ∀ j, j ≠ k → (∑ i, |A i j| * p i) < diag d B j * p j)
    (hrow : ∀ i, i ≠ k → (∑ j, |A i j| * r j) < (d i + applyRow B ℓ i) * r i)
    (hγ : 1 + g^2 ≤ γ)
    (hcost : 0 < diag d B k - pivotCost p r B k -
      γ * ∑ j ∈ univ.erase k, (p j * diag d B j * r j + pivotCost p r B j) * (r j)^2)
    (hzk : z k = 1) (ha : 0 ≤ α)
    (hz : ∀ j, diag d B j * z j - ∑ i, z i * A i j = if j = k then α else 0)
    (hg : m k ≤ g) (hℓ : ∀ i, ℓ i ≤ t i)
    (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1)
    (hm : ∀ i, 0 ≤ m i) (hm2 : ∀ i, (m i)^2 = (x i)^2 + (y i)^2)
    (hunit : ∀ i, (t i)^2 * (1 + (m i)^2) = 1)
    (hx : ∀ i, (d i + applyRow B t i) * x i = applyRow A (fun j => t j * x j) i)
    (hy : ∀ i, (d i + applyRow B t i) * y i = applyRow A (fun j => t j * y j) i) :
    x = 0 ∧ y = 0 := by
  have bx := Pivot.component hB hr hrk hrow hℓ ht ht1 hx
  have by' := Pivot.component hB hr hrk hrow hℓ ht ht1 hy
  have hk : x k = 0 ∧ y k = 0 := by
    by_contra hne
    have hmpos : 0 < (m k)^2 := by
      rw [hm2]
      by_cases hxk : x k = 0
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
          (sq_pos_of_ne_zero (fun hyk => hne ⟨hxk, hyk⟩))
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hxk) (sq_nonneg _)
    have hspos : 0 < 1 - t k := by
      apply sub_pos.mpr
      apply (ht1 k).lt_of_ne
      intro he
      have hu := hunit k
      rw [he, one_pow, one_mul] at hu
      linarith only [hu, hmpos]
    have hv : ∃ v : ι → ℝ, v k = 1 ∧ (∀ i, |v i| ≤ r i) ∧
        ∀ i, (d i + applyRow B t i) * v i = applyRow A (fun j => t j * v j) i := by
      by_cases hxk : x k = 0
      · exact Pivot.normalize (fun hyk => hne ⟨hxk, hyk⟩) by' hy
      · exact Pivot.normalize hxk bx hx
    obtain ⟨v, hvk, hb, hvfix⟩ := hv
    have hprod (i : ι) : |z i * v i| ≤ p i * r i := by
      rw [abs_mul]
      exact mul_le_mul (Pivot.left_bound hp hpk hcol hzk hz i) (hb i)
        (abs_nonneg _) (hp i).le
    have hdef := Pivot.deficit_bound hg hm hγ ht ht1 hunit hm2 bx by'
    have hest := Pivot.estimate (s := fun j => 1 - t j) hd hB hzk hvk hprod
      (fun j => sub_nonneg.mpr (ht1 j)) hdef
    rw [← Pivot.identity hz hvk hvfix] at hest
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hcost) hspos).not_le
      ((mul_nonneg ha (ht k).le).trans hest)
  constructor
  · funext i
    simpa only [hk.1, abs_zero, mul_zero, abs_nonpos_iff] using bx i
  · funext i
    simpa only [hk.2, abs_zero, mul_zero, abs_nonpos_iff] using by' i

#print axioms Pivot.maximum
#print axioms Pivot.component
#print axioms Pivot.left_bound
#print axioms Pivot.deficit_bound
#print axioms Pivot.pairing
#print axioms Pivot.estimate
#print axioms pivot_exclusion

end
end Gap
