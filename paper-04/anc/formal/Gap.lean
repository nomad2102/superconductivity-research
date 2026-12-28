import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- A finite supporting potential suffices. Use the t coordinate and split the
   slope 1/t - t into 2(1-t) and the decreasing remainder (1-t)^2/t. -/
namespace Gap
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def slope (t : ℝ) : ℝ := 1 / t - t

def tail (t : ℝ) : ℝ := (1 - t)^2 / t

lemma tail_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    tail y ≤ tail x := by
  unfold tail
  rw [div_le_div_iff (hx.trans_le hxy) hx]
  have h : (1-y)^2 ≤ (1-x)^2 := by nlinarith
  exact mul_le_mul h hxy hx.le (sq_nonneg _)

lemma split_slope {x : ℝ} (hx : 0 < x) : slope x = 2 * (1-x) + tail x := by
  unfold slope tail
  field_simp
  ring

/-- On any finite set, construct a primitive of a decreasing slope in the
    supporting-line sense. Extend the primitive from the smallest remaining
    point b to a new minimum a, using slope f a on that interval. -/
lemma primitive (S : Finset ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → f y ≤ f x) :
    ∃ H : ℝ → ℝ, ∀ x ∈ S, ∀ y ∈ S, H x - H y ≤ f x * (y-x) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨a, ha, hmin⟩ := exists_min_image S id hne
      let T := S.erase a
      have subT : T ⊆ S := erase_subset a S
      have hlt : T ⊂ S := erase_ssubset ha
      obtain ⟨H, hH⟩ := ih T hlt (fun x hx y hy => hf x (subT hx) y (subT hy))
      by_cases hneT : T.Nonempty
      · obtain ⟨b, hb, hbmin⟩ := exists_min_image T id hneT
        have hab : a ≤ b := hmin b (subT hb)
        let c := H b + f a * (b-a)
        refine ⟨fun x => if x = a then c else H x, ?_⟩
        intro x hx y hy
        by_cases hxa : x = a
        · subst x
          by_cases hya : y = a
          · subst y
            simp
          · have hyT : y ∈ T := mem_erase.mpr ⟨hya, hy⟩
            have hby : b ≤ y := hbmin y hyT
            have h1 := hH b hb y hyT
            have h2 := mul_le_mul_of_nonneg_right (hf a ha b (subT hb) hab)
              (sub_nonneg.mpr hby)
            simp [hya, c]
            linarith
        · have hxT : x ∈ T := mem_erase.mpr ⟨hxa, hx⟩
          by_cases hya : y = a
          · subst y
            have h1 := hH x hxT b hb
            have h2 := mul_le_mul_of_nonneg_right (hf a ha x hx (hmin x hx))
              (sub_nonneg.mpr hab)
            simp [hxa, c]
            linarith
          · simp only [if_neg hxa, if_neg hya]
            exact hH x hxT y (mem_erase.mpr ⟨hya, hy⟩)
      · refine ⟨fun _ => 0, ?_⟩
        have single (x : ℝ) (hx : x ∈ S) : x = a := by
          by_contra h
          exact hneT ⟨x, mem_erase.mpr ⟨h, hx⟩⟩
        intro x hx y hy
        simp [single x hx, single y hy]
    · exact ⟨fun _ => 0, fun x hx => (hne ⟨x, hx⟩).elim⟩

/-- Directed edge inequality with the square retained and P(1) = 0. -/
lemma directed_edge (S : Finset ℝ) (hs : ∀ x ∈ S, 0 < x ∧ x ≤ 1) :
    ∃ P : ℝ → ℝ, P 1 = 0 ∧ ∀ x ∈ S, ∀ y ∈ S,
       P x - P y + (y-x)^2 ≤ slope x * (y-x) := by
  obtain ⟨H, hH⟩ := primitive S tail
    (fun x hx y hy hxy => tail_anti (hs x hx).1 hxy (hs y hy).2)
  refine ⟨fun x => H x - H 1 + (1-x)^2, by simp, ?_⟩
  intro x hx y hy
  rw [split_slope (hs x hx).1]
  calc
    _ = H x - H y + 2*(1-x)*(y-x) := by ring
    _ ≤ tail x * (y-x) + 2*(1-x)*(y-x) := add_le_add (hH x hx y hy) le_rfl
    _ = _ := by ring

lemma edge_dual {P : ℝ → ℝ} {t y : ℝ}
    (h : P t - P y + (y-t)^2 ≤ slope t * (y-t)) (r : ℝ) :
    P t - r^2 - P y ≤ (slope t - 2*r) * (y - t) := by
  linarith only [h, sq_nonneg (y - t - r)]

variable {ι : Type*} [Fintype ι]

def applyRow (A : ι → ι → ℝ) (u : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, A i j * u j

def diag (d : ι → ℝ) (B : ι → ι → ℝ) (i : ι) : ℝ :=
  d i + ∑ j, B i j

def drift (d t : ι → ℝ) (B : ι → ι → ℝ) (i : ι) : ℝ :=
  d i * (1 - t i) + ∑ j, B i j * (t j - t i)

def residual (d : ι → ℝ) (A B : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  diag d B i * x i - applyRow A x i

def energy (d w g : ι → ℝ) (A B : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, w i * (x i * residual d A B x i +
    (residual d A B x i)^2 / (diag d B i * (g i)^2))

variable {d w g t u : ι → ℝ} {A B : ι → ι → ℝ}

lemma diag_pos (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (i : ι) : 0 < diag d B i :=
  add_pos_of_pos_of_nonneg (hd i) (sum_nonneg fun j _ => hB i j)

lemma drift_eq (d t : ι → ℝ) (B : ι → ι → ℝ) (i : ι) :
    drift d t B i = d i + applyRow B t i - diag d B i * t i := by
  unfold drift applyRow diag
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
  ring

lemma row_remainder (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    {P : ℝ → ℝ} (hp : P 1 = 0)
    (hbaseEdge : ∀ i, P (t i) - P 1 + (1-t i)^2 ≤ slope (t i) * (1-t i))
    (hpair : ∀ i j, P (t i) - P (t j) + (t j-t i)^2 ≤ slope (t i) * (t j-t i))
    (i : ι) :
    diag d B i * P (t i) - (∑ j, B i j * P (t j)) +
      (drift d t B i)^2 / diag d B i ≤ slope (t i) * drift d t B i := by
  let D := diag d B i
  let e := drift d t B i
  let r := e / D
  let a := P (t i) - r^2
  let b := slope (t i) - 2*r
  have hterm (j : ι) : B i j * a - B i j * P (t j) ≤
      b * (B i j * (t j - t i)) := by
    have h := mul_le_mul_of_nonneg_left (edge_dual (hpair i j) r) (hB i j)
    rw [mul_sub, mul_left_comm] at h
    exact h
  have hsum : (∑ j, B i j) * a - (∑ j, B i j * P (t j)) ≤
      b * (∑ j, B i j * (t j - t i)) := by
    rw [sum_mul, ← sum_sub_distrib, mul_sum]
    exact sum_le_sum (fun j _ => hterm j)
  have hbase : d i * a ≤ b * (d i * (1 - t i)) := by
    have h := edge_dual (hbaseEdge i) r
    rw [hp, sub_zero] at h
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (hd i).le
  have hall : D * a - (∑ j, B i j * P (t j)) ≤ b * e := by
    dsimp only [D, diag, e, drift]
    rw [add_mul, add_sub_assoc, mul_add]
    exact add_le_add hbase hsum
  have hD : 0 < D := diag_pos hd hB i
  have hid : D * a - (∑ j, B i j * P (t j)) - b * e =
      D * P (t i) - (∑ j, B i j * P (t j)) +
        e^2 / D - slope (t i) * e := by
    dsimp only [a, b, r]
    field_simp
    ring
  have hneg := sub_nonpos.mpr hall
  rw [hid] at hneg
  exact sub_nonpos.mp hneg

lemma weighted_balance {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hbal : ∀ j, (∑ i, w i * B i j) ≤ w j * diag d B j) :
    (∑ i, w i * (∑ j, B i j * p j)) ≤ ∑ i, w i * (diag d B i * p i) := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hbal j) (hp j)

lemma residual_row {z x t e D g : ℝ} (ht : 0 < t) (hD : 0 < D) (hg : 0 < g)
    (hunit : x^2 + t^2 = 1) (hgap : |x| ≤ g * t) (hres : t * z = -e * x) :
    x * z + z^2 / (D * g^2) ≤ -slope t * e + e^2 / D := by
  have hid : x * z = -slope t * e := by
    have hm : slope t * t = x^2 := by
      unfold slope
      rw [sub_mul, div_mul_cancel₀ _ ht.ne']
      nlinarith
    apply mul_right_cancel₀ ht.ne'
    calc
      x * z * t = x * (t * z) := by ring
      _ = -(slope t * t) * e := by rw [hres, hm]; ring
      _ = _ := by ring
  have ha : |z| ≤ |e| * g := by
    apply (mul_le_mul_iff_of_pos_right ht).mp
    calc
      |z| * t = |t * z| := by rw [abs_mul, abs_of_pos ht, mul_comm]
      _ = |e| * |x| := by rw [hres, abs_mul, abs_neg]
      _ ≤ |e| * (g*t) := mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  have hs : z^2 ≤ e^2 * g^2 := by
    have h := pow_le_pow_left (abs_nonneg z) ha 2
    rwa [sq_abs, mul_pow, sq_abs] at h
  rw [hid]
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff (by positivity) hD]
  linarith only [mul_le_mul_of_nonneg_right hs hD.le]

theorem signed_inequality
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 < g i)
    (hbal : ∀ j, (∑ i, w i * B i j) ≤ w j * diag d B j)
    (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1)
    (hunit : ∀ i, (u i)^2 + (t i)^2 = 1)
    (hgap : ∀ i, |u i| ≤ g i * t i)
    (hfix : ∀ i, applyRow A u i * t i = (d i + applyRow B t i) * u i) :
    energy d w g A B u ≤ 0 := by
  classical
  let S := insert (1 : ℝ) (univ.image t)
  have h1 : (1 : ℝ) ∈ S := mem_insert_self _ _
  have hin (i : ι) : t i ∈ S := mem_insert_of_mem (mem_image_of_mem t (mem_univ i))
  have hs : ∀ x ∈ S, 0 < x ∧ x ≤ 1 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨zero_lt_one, le_rfl⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact ⟨ht i, ht1 i⟩
  obtain ⟨P, hP, hed⟩ := directed_edge S hs
  let p := fun i => P (t i)
  have hp (i : ι) : 0 ≤ p i := by
    have h := hed 1 h1 (t i) (hin i)
    rw [hP, show slope 1 = 0 by simp [slope]] at h
    dsimp only [p]
    linarith only [h, sq_nonneg (t i - 1)]
  have row (i : ι) :
      w i * (u i * residual d A B u i +
        (residual d A B u i)^2 / (diag d B i * (g i)^2)) ≤
      w i * (∑ j, B i j * p j) - w i * (diag d B i * p i) := by
    have hr : t i * residual d A B u i = -drift d t B i * u i := by
      rw [drift_eq, residual]
      linarith only [hfix i]
    have hs := residual_row (ht i) (diag_pos hd hB i) (hg i) (hunit i) (hgap i) hr
    have he := row_remainder (t := t) hd hB hP
      (fun k => hed _ (hin k) _ h1) (fun k j => hed _ (hin k) _ (hin j)) i
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hw i).le
    dsimp only [p]
    linarith only [hs, he]
  unfold energy
  refine (sum_le_sum (fun i _ => row i)).trans ?_
  rw [sum_sub_distrib]
  exact sub_nonpos.mpr (weighted_balance hp hbal)

/-- Strict positivity of the complete residual quadratic form rules out any nonzero
    solution on this finite block, with no symmetry assumption on A or B. -/
theorem signed_exclusion
    (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 < g i)
    (hbal : ∀ j, (∑ i, w i * B i j) ≤ w j * diag d B j)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < energy d w g A B x)
    (ht : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1)
    (hunit : ∀ i, (u i)^2 + (t i)^2 = 1)
    (hgap : ∀ i, |u i| ≤ g i * t i)
    (hfix : ∀ i, applyRow A u i * t i = (d i + applyRow B t i) * u i) :
    u = 0 := by
  by_contra h
  exact (hpos u h).not_le (signed_inequality hd hB hw hg hbal ht ht1 hunit hgap hfix)

/-- Z-aware criterion. Inputs a and b already include the d normalizers,
    so a i j = A i j / d j and b i j = B i j / d i. -/
theorem positive_part {x v : ι → ℝ} {a b : ι → ι → ℝ}
    (ht : ∀ j, 0 < t j) (ht1 : ∀ j, t j ≤ 1)
    (hb : ∀ i j, 0 ≤ b i j) (hv : ∀ i, 0 < v i)
    (hgain : ∀ i, (∑ j, max (|a i j| * (v j / v i) - b i j) 0) < 1)
    (hfix : ∀ i, (1 + ∑ j, t j * b i j) * x i = ∑ j, t j * a i j * x j) :
    x = 0 := by
  classical
  by_contra hne
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  change x k ≠ 0 at hk
  obtain ⟨i, _, hmax⟩ := exists_max_image univ (fun j => |x j| / v j)
    ⟨k, mem_univ k⟩
  have hpos : 0 < |x i| := by
    have hc : 0 < |x i| / v i :=
      (div_pos (abs_pos.mpr hk) (hv k)).trans_le (hmax k (mem_univ k))
    have hp := mul_pos hc (hv i)
    rwa [div_mul_cancel₀ _ (hv i).ne'] at hp
  have hx (j : ι) : |x j| ≤ (v j / v i) * |x i| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (hv i), mul_comm (v j)]
    exact (div_le_div_iff (hv j) (hv i)).mp (hmax j (mem_univ j))
  let G := fun j => max (|a i j| * (v j / v i) - b i j) 0
  have hstep (j : ι) :
      |t j * a i j * x j| - t j * b i j * |x i| ≤ G j * |x i| := by
    have htj : 0 ≤ t j := (ht j).le
    rw [abs_mul, abs_mul, abs_of_nonneg htj]
    calc
      _ ≤ t j * |a i j| * (v j / v i * |x i|) - t j * b i j * |x i| :=
        sub_le_sub (mul_le_mul_of_nonneg_left (hx j)
          (mul_nonneg htj (abs_nonneg _))) le_rfl
      _ = t j * ((|a i j| * (v j / v i) - b i j) * |x i|) := by ring
      _ ≤ t j * (G j * |x i|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le) htj
      _ ≤ G j * |x i| := mul_le_of_le_one_left
        (mul_nonneg (le_max_right _ _) hpos.le) (ht1 j)
  have hz : 0 ≤ 1 + ∑ j, t j * b i j :=
    add_nonneg zero_le_one (sum_nonneg fun j _ => mul_nonneg (ht j).le (hb i j))
  have htri := abs_sum_le_sum_abs (fun j => t j * a i j * x j) univ
  rw [← hfix i, abs_mul, abs_of_nonneg hz, add_mul, one_mul] at htri
  have hs := sum_le_sum (s := univ) (fun j _ => hstep j)
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul] at hs
  have hs' : (∑ j, G j) * |x i| < |x i| :=
    mul_lt_of_lt_one_left hpos (hgain i)
  linarith only [htri, hs, hs']

/-- Exact positive square-root convention is encoded by R > 0 and R² = ω² + Δ²
    with ω = h*d. The finite equations use the unnormalized matrices A and B. -/
structure Solution (d : ι → ℝ) (A B : ι → ι → ℝ) (h : ℝ) where
  gap : ι → ℝ
  R : ι → ℝ
  pos : 0 < h
  dpos : ∀ i, 0 < d i
  Rpos : ∀ i, 0 < R i
  square : ∀ i, (R i)^2 = (h * d i)^2 + (gap i)^2
  eqn : ∀ i, (1 + h / (h * d i) * applyRow B (fun j => h * d j / R j) i) *
    gap i = h * applyRow A (fun j => gap j / R j) i

namespace Solution

variable {h : ℝ} (s : Solution d A B h)

def tau (i : ι) : ℝ := h * d i / s.R i
def coord (i : ι) : ℝ := s.gap i / s.R i

lemma tau_pos (i : ι) : 0 < s.tau i :=
  div_pos (mul_pos s.pos (s.dpos i)) (s.Rpos i)

lemma tau_le (i : ι) : s.tau i ≤ 1 := by
  unfold tau
  rw [div_le_iff₀ (s.Rpos i), one_mul]
  nlinarith only [s.square i, sq_nonneg (s.gap i), s.Rpos i, mul_pos s.pos (s.dpos i)]

lemma norm (i : ι) : (s.coord i)^2 + (s.tau i)^2 = 1 := by
  unfold coord tau
  rw [div_pow, div_pow, ← add_div, add_comm, ← s.square i,
      div_self (pow_ne_zero 2 (s.Rpos i).ne')]

lemma normalized (i : ι) :
    applyRow A s.coord i * s.tau i = (d i + applyRow B s.tau i) * s.coord i := by
  have H : (1 + h / (h * d i) * applyRow B s.tau i) * s.gap i =
      h * applyRow A s.coord i := s.eqn i
  have hd := s.dpos i
  have hh := s.pos
  have hc : d i * (1 + h / (h * d i) * applyRow B s.tau i) =
      d i + applyRow B s.tau i := by field_simp; ring
  change _ * (h * d i / s.R i) = _ * (s.gap i / s.R i)
  rw [← hc, ← mul_div_assoc, ← mul_div_assoc]
  congr 1
  calc
    _ = d i * (h * applyRow A s.coord i) := by ring
    _ = _ := by rw [← H]; ring

theorem signed
    (hB : ∀ i j, 0 ≤ B i j)
    (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 < g i)
    (hbal : ∀ j, (∑ i, w i * B i j) ≤ w j * diag d B j)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < energy d w g A B x)
    (hencl : ∀ i, |s.gap i| ≤ g i * (h * d i)) :
    s.gap = 0 := by
  have hu (i : ι) : |s.coord i| ≤ g i * s.tau i := by
    unfold coord tau
    rw [abs_div, abs_of_pos (s.Rpos i), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hencl i) (s.Rpos i).le
  have hz := signed_exclusion s.dpos hB hw hg hbal hpos s.tau_pos s.tau_le
    s.norm hu s.normalized
  funext i
  have hi : s.gap i / s.R i = 0 := congrFun hz i
  have hx := congrArg (fun z => z * s.R i) hi
  dsimp at hx
  rwa [div_mul_cancel₀ _ (s.Rpos i).ne', zero_mul] at hx

theorem positive {v : ι → ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hv : ∀ i, 0 < v i)
    (hgain : ∀ i, (∑ j, max (|A i j / d j| * (v j / v i) - B i j / d i) 0) < 1) :
    s.gap = 0 := by
  apply positive_part (a := fun i j => A i j / d j)
    (b := fun i j => B i j / d i) s.tau_pos s.tau_le
    (fun i j => div_nonneg (hB i j) (s.dpos i).le) hv hgain
  intro i
  have hh := s.pos
  have hd := s.dpos i
  have hr : (∑ j, s.tau j * (A i j / d j) * s.gap j) =
      h * applyRow A s.coord i := by
    unfold applyRow
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    have hj := s.dpos j
    have hw := s.Rpos j
    unfold tau coord
    field_simp
    ring
  have hl : (∑ j, s.tau j * (B i j / d i)) =
      h / (h * d i) * applyRow B s.tau i := by
    unfold applyRow
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    field_simp
    ring
  rw [hr, hl]
  exact s.eqn i


/-- A data-only enclosure. Any positive g with this row budget bounds all
    solutions. Tighter enclosures may be supplied to signed directly. -/
lemma enclose
    (hB : ∀ i j, 0 ≤ B i j)
    (budget : ∀ i, (∑ j, |A i j|) ≤ d i * g i) (i : ι) :
    |s.gap i| ≤ g i * (h * d i) := by
  have hu (j : ι) : |s.coord j| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [s.norm j, sq_nonneg (s.tau j),
      sq_nonneg (s.coord j - 1), sq_nonneg (s.coord j + 1)]
  have hA : |applyRow A s.coord i| ≤ d i * g i := by
    unfold applyRow
    refine (abs_sum_le_sum_abs (fun j => A i j * s.coord j) univ).trans ((sum_le_sum ?_).trans (budget i))
    intro j _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hu j)
  let Z := 1 + h / (h * d i) * applyRow B s.tau i
  have hZ : 1 ≤ Z := by
    have hrow : 0 ≤ applyRow B s.tau i :=
      sum_nonneg fun j _ => mul_nonneg (hB i j) (s.tau_pos j).le
    exact le_add_of_nonneg_right
      (mul_nonneg (div_nonneg s.pos.le (mul_pos s.pos (s.dpos i)).le) hrow)
  have hE : Z * s.gap i = h * applyRow A s.coord i := s.eqn i
  calc
    |s.gap i| ≤ Z * |s.gap i| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hZ (abs_nonneg (s.gap i))
    _ = |Z * s.gap i| := by rw [abs_mul, abs_of_nonneg (zero_le_one.trans hZ)]
    _ = h * |applyRow A s.coord i| := by rw [hE, abs_mul, abs_of_pos s.pos]
    _ ≤ h * (d i * g i) := mul_le_mul_of_nonneg_left hA s.pos.le
    _ = _ := by ring

theorem signed_from_rows
    (hB : ∀ i j, 0 ≤ B i j)
    (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 < g i)
    (hbal : ∀ j, (∑ i, w i * B i j) ≤ w j * diag d B j)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < energy d w g A B x)
    (budget : ∀ i, (∑ j, |A i j|) ≤ d i * g i) :
    s.gap = 0 :=
  s.signed hB hw hg hbal hpos (s.enclose hB budget)

end Solution

#print axioms directed_edge
#print axioms row_remainder
#print axioms signed_inequality
#print axioms signed_exclusion

#print axioms positive_part
#print axioms Solution.signed
#print axioms Solution.positive
#print axioms Solution.signed_from_rows

end
end Gap
