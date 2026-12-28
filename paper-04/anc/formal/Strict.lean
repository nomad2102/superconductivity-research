import Gap

/- Theorem 2. Complex vectors are represented by two real functions.
   A finite support argument replaces integration. Inserting a midpoint
   makes each active edge to the base point strictly dissipative. -/
namespace Gap
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

lemma tail_strict {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ 1) :
    tail y < tail x := by
  unfold tail
  rw [div_lt_div_iff (hx.trans hxy) hx]
  have h : (1-y)^2 < (1-x)^2 := by nlinarith
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h hx)
    (mul_le_mul_of_nonneg_left hxy.le (sq_nonneg _))

lemma strict_base {P : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (h1 : x < 1)
    (h : P x - P ((x+1)/2) + ((x+1)/2-x)^2 ≤ slope x * ((x+1)/2-x))
    (h' : P ((x+1)/2) - P 1 + (1-(x+1)/2)^2 ≤
      slope ((x+1)/2) * (1-(x+1)/2)) :
    P x - P 1 + (1-x)^2 < slope x * (1-x) := by
  have hm : 0 < (x+1)/2 := by linarith
  have ht : tail ((x+1)/2) < tail x :=
    tail_strict hx (by linarith) (by linarith)
  rw [split_slope hx] at h ⊢
  rw [split_slope hm] at h'
  linarith only [h, h', mul_lt_mul_of_pos_right ht (sub_pos.mpr h1)]

variable {ι : Type*} [Fintype ι]
variable {A B : ι → ι → ℝ} {d w g t x y : ι → ℝ}

def slack (P : ℝ → ℝ) (v : ℝ) : ℝ :=
  slope v * (1-v) - (P v - P 1 + (1-v)^2)

lemma strong_potential (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1) :
    ∃ P : ℝ → ℝ, P 1 = 0 ∧ (∀ i, 0 ≤ P (t i)) ∧
    (∀ i, 0 ≤ slack P (t i)) ∧ (∀ i, t i < 1 → 0 < slack P (t i)) ∧
    (∀ i j, P (t i) - P (t j) + (t j-t i)^2 ≤ slope (t i) * (t j-t i)) := by
  classical
  let T := univ.image t
  let S := insert (1 : ℝ) (T ∪ T.image (fun q => (q+1)/2))
  have h1 : (1 : ℝ) ∈ S := mem_insert_self _ _
  have hi (i : ι) : t i ∈ T := mem_image_of_mem t (mem_univ i)
  have hin (i : ι) : t i ∈ S := mem_insert_of_mem (mem_union_left _ (hi i))
  have hmid (i : ι) : (t i+1)/2 ∈ S :=
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (hi i)))
  have hs : ∀ v ∈ S, 0 < v ∧ v ≤ 1 := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨zero_lt_one, le_rfl⟩
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact ⟨ht i, ht1 i⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hq
      constructor <;> linarith [ht i, ht1 i]
  obtain ⟨P,hP,hed⟩ := directed_edge S hs
  refine ⟨P,hP,?_,fun i => sub_nonneg.mpr (hed _ (hin i) _ h1),
    fun i h => sub_pos.mpr (strict_base (ht i) h
      (hed _ (hin i) _ (hmid i)) (hed _ (hmid i) _ h1)),
    fun i j => hed _ (hin i) _ (hin j)⟩
  intro i
  have h := hed 1 h1 (t i) (hin i)
  rw [hP, show slope 1 = 0 by simp [slope]] at h
  linarith only [h,sq_nonneg (t i-1)]

lemma strong_row (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    {P : ℝ → ℝ} (hp : P 1 = 0)
    (hpair : ∀ i j, P (t i) - P (t j) + (t j-t i)^2 ≤ slope (t i) * (t j-t i))
    (i : ι) :
    diag d B i * P (t i) - (∑ j, B i j * P (t j)) +
      (drift d t B i)^2 / diag d B i + d i * slack P (t i)
      ≤ slope (t i) * drift d t B i := by
  let D := diag d B i
  let e := drift d t B i
  let r := e / D
  let a := P (t i) - r^2
  let b := slope (t i) - 2*r
  have hsum : (∑ j, B i j) * a - (∑ j, B i j * P (t j)) ≤
      b * (∑ j, B i j * (t j - t i)) := by
    rw [sum_mul, ← sum_sub_distrib, mul_sum]
    apply sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_left (edge_dual (hpair i j) r) (hB i j)
    rw [mul_sub, mul_left_comm] at h
    exact h
  have hbase : d i * a + d i * slack P (t i) ≤ b * (d i * (1 - t i)) := by
    rw [← mul_add, mul_left_comm b]
    apply mul_le_mul_of_nonneg_left _ (hd i).le
    dsimp only [a,b,slack]
    rw [hp]
    linarith only [sq_nonneg (1-t i-r)]
  have hall : D * a - (∑ j, B i j * P (t j)) + d i * slack P (t i) ≤ b * e := by
    dsimp only [D, diag, e, drift]
    rw [add_mul, mul_add]
    linarith only [hbase, hsum]
  have hD : 0 < D := diag_pos hd hB i
  have hid : D * a - (∑ j, B i j * P (t j)) - b * e =
      D * P (t i) - (∑ j, B i j * P (t j)) +
        e^2 / D - slope (t i) * e := by
    dsimp only [a, b, r]
    field_simp
    ring
  rw [← sub_nonpos, add_sub_right_comm, ← hid]
  linarith only [hall]

lemma pair_row {x y z q t e D g : ℝ} (ht : 0 < t) (hD : 0 < D) (hg : 0 < g)
    (hunit : x^2 + y^2 + t^2 = 1) (hgap : x^2 + y^2 ≤ g^2 * t^2)
    (hz : t * z = -e * x) (hq : t * q = -e * y) :
    (x*z + z^2 / (D*g^2)) + (y*q + q^2 / (D*g^2)) ≤ -slope t * e + e^2 / D := by
  have hid : x*z+y*q = -slope t * e := by
    have hm : slope t * t = x^2+y^2 := by
      unfold slope
      rw [sub_mul, div_mul_cancel₀ _ ht.ne']
      linarith only [hunit]
    apply mul_right_cancel₀ ht.ne'
    calc
      _ = x * (t*z) + y * (t*q) := by ring
      _ = -(slope t * t) * e := by rw [hz,hq,hm]; ring
      _ = _ := by ring
  have hs : z^2+q^2 ≤ e^2 * g^2 := by
    apply (mul_le_mul_iff_of_pos_left (pow_pos ht 2)).mp
    calc
      _ = (t*z)^2 + (t*q)^2 := by ring
      _ = e^2 * (x^2+y^2) := by rw [hz,hq]; ring
      _ ≤ e^2 * (g^2*t^2) := mul_le_mul_of_nonneg_left hgap (sq_nonneg _)
      _ = _ := by ring
  rw [add_add_add_comm, hid, ← add_div]
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff (by positivity) hD]
  linarith only [mul_le_mul_of_nonneg_right hs hD.le]

lemma component_link (d t x : ι → ℝ) (A B : ι → ι → ℝ)
    (h : ∀ i, (d i + applyRow B t i) * x i = applyRow A (fun j => t j * x j) i)
    (i : ι) :
    t i * residual d A B (fun j => t j * x j) i =
      -drift d t B i * (t i * x i) := by
  rw [drift_eq, residual, ← h i]
  ring

def coord (t x : ι → ℝ) : ι → ℝ := fun j => t j * x j

/-- Theorem 2 in real coordinates. The sum of the two energies is the
    Hermitian form of the real symmetric matrix J on u = tx + i ty. -/
theorem strict_residual
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 < g i)
    (hbal : ∀ j, (∑ i, w i * B i j) ≤ w j * diag d B j)
    (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1)
    (hunit : ∀ i, (t i)^2 * (1 + (x i)^2 + (y i)^2) = 1)
    (hgap : ∀ i, (x i)^2 + (y i)^2 ≤ (g i)^2)
    (hx : ∀ i, (d i + applyRow B t i) * x i = applyRow A (coord t x) i)
    (hy : ∀ i, (d i + applyRow B t i) * y i = applyRow A (coord t y) i)
    (hne : ¬(x = 0 ∧ y = 0)) :
    energy d w g A B (coord t x) + energy d w g A B (coord t y) < 0 := by
  classical
  obtain ⟨P, hP, hp, hsl, hsl', hedge⟩ := strong_potential ht ht1
  have active : ∃ k, t k < 1 := by
    by_contra h
    have hn (i : ι) : (x i)^2 + (y i)^2 = 0 := by
      have hh := hunit i
      rw [le_antisymm (ht1 i) (le_of_not_gt (fun a => h ⟨i,a⟩))] at hh
      linarith only [hh]
    apply hne
    constructor
    · funext i
      change x i = 0
      nlinarith only [hn i,sq_nonneg (y i)]
    · funext i
      change y i = 0
      nlinarith only [hn i,sq_nonneg (x i)]
  obtain ⟨k,hk⟩ := active
  let S := fun i => w i * (d i * slack P (t i))
  have hspos : 0 < ∑ i, S i :=
    sum_pos' (fun i _ => mul_nonneg (hw i).le (mul_nonneg (hd i).le (hsl i)))
      ⟨k,mem_univ k,mul_pos (hw k) (mul_pos (hd k) (hsl' k hk))⟩
  let p := fun i => P (t i)
  have hsum : energy d w g A B (coord t x) + energy d w g A B (coord t y) +
      ∑ i, S i ≤ (∑ i, w i * (∑ j, B i j * p j)) -
      ∑ i, w i * (diag d B i * p i) := by
    unfold energy
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    have hn : (coord t x i)^2 + (coord t y i)^2 + (t i)^2 = 1 := by
      unfold coord
      linarith only [hunit i]
    have hb : (coord t x i)^2 + (coord t y i)^2 ≤ (g i)^2 * (t i)^2 := by
      unfold coord
      linarith only [mul_le_mul_of_nonneg_right (hgap i) (sq_nonneg (t i))]
    have hr := pair_row (ht i) (diag_pos hd hB i) (hg i) hn hb
      (component_link d t x A B hx i) (component_link d t y A B hy i)
    have he := strong_row hd hB hP hedge i
    dsimp only [S,p]
    rw [← mul_add, ← mul_add, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hw i).le
    unfold coord at *
    linarith only [hr,he]
  have hc := hsum.trans (sub_nonpos.mpr (weighted_balance (p := p) hp hbal))
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hspos) hc

theorem semidefinite_exclusion
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 < g i)
    (hbal : ∀ j, (∑ i, w i * B i j) ≤ w j * diag d B j)
    (hpsd : ∀ v, 0 ≤ energy d w g A B v)
    (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1)
    (hunit : ∀ i, (t i)^2 * (1 + (x i)^2 + (y i)^2) = 1)
    (hgap : ∀ i, (x i)^2 + (y i)^2 ≤ (g i)^2)
    (hx : ∀ i, (d i + applyRow B t i) * x i = applyRow A (coord t x) i)
    (hy : ∀ i, (d i + applyRow B t i) * y i = applyRow A (coord t y) i) :
    x = 0 ∧ y = 0 := by
  by_contra hne
  exact (strict_residual hd hB hw hg hbal ht ht1 hunit hgap hx hy hne).not_le
    (add_nonneg (hpsd _) (hpsd _))

#print axioms strong_potential
#print axioms strong_row
#print axioms pair_row
#print axioms strict_residual
#print axioms semidefinite_exclusion
end
end Gap
