import Below
import SpinData
import TailRoot
import Onset

/- Classification of the actual eight-frequency system. The equations
   use real and imaginary parts, including the shared positive square root.
   The positive side uses a continuous tail solution instead of degree. -/
namespace Gap
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

lemma real_solves {ι : Type*} [Fintype ι] {d y : ι → ℝ} {A B : ι → ι → ℝ}
    (h : ∀ i, force d A B y i = 0) : solves d A B y 0 := by
  constructor
  · intro i
    have he : scale y 0 = tauR y := by funext j; simp [scale,tauR]
    change (d i + applyRow B (scale y 0) i) * y i = applyRow A (fun j => scale y 0 j * y j) i
    rw [he]
    exact sub_eq_zero.mp (h i)
  · intro i
    simp [applyRow]

lemma opposite {ι : Type*} [Fintype ι] {d y : ι → ℝ} {A B : ι → ι → ℝ}
    (h : ∀ i, force d A B y i = 0) : ∀ i, force d A B (-y) i = 0 := by
  intro i
  have he : tauR (-y) = tauR y := by funext j; simp [tauR]
  rw [force,he]
  have hf := sub_eq_zero.mp (h i)
  simp only [Pi.neg_apply,mul_neg,applyRow,sum_neg_distrib,sub_eq_zero]
  exact congrArg Neg.neg hf

open Separation (I vec)
open SpinBounds

def eight (l : ℝ) (x y : I → ℝ) := solves eisD (eisA l) (eisB l) x y

theorem det_eq (l : ℝ) :
    (linearization (diag eisD (eisB l)) (eisA l)).det = (Onset.eisM l).det := by
  congr 1

theorem below {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1157/1000)
    (hdet : 0 ≤ (Onset.eisM l).det) {x y : I → ℝ} (h : eight l x y) :
    x = 0 ∧ y = 0 :=
  Window.exclude hl hu (by rw [det_eq]; exact hdet) h

lemma row_strict {l : ℝ} (h : Valid l) (i : I) (hi : i ≠ 0) :
    (∑ j, |eisA l i j| * vec R j) < (eisD i + applyRow (eisB l) (Window.val V) i) * vec R i := by
  have hE : 0 < E l i :=
    add_pos_of_pos_of_nonneg (d_pos i)
      (sum_nonneg fun j _ => mul_nonneg (h.normal i j) (v_nonneg j))
  refine lt_of_le_of_lt (le_trans ?_ (h.row i hi)) ?_
  · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (r_pos j).le
  · exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left hE (by norm_num)) (r_pos i)

lemma contraction_bound {l : ℝ} (h : Valid l) (i : I) (hi : i ≠ 0) :
    (∑ j, if j = 0 then (0:ℝ) else max |eisA l i j| (eisB l i j) * vec R j) ≤
    (9/10) * (eisD i + applyRow (eisB l) (Window.val V) i) * vec R i := by
  refine le_trans ?_ (h.row i hi)
  apply sum_le_sum
  intro j _
  split
  · exact mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (r_pos j).le
  · exact le_rfl

def TailPath (l : ℝ) : Prop :=
  ∃ Y : ℝ → I → ℝ, Continuous Y ∧ (∀ x, Y x 0 = x) ∧ Y 0 = 0 ∧
    (∀ x i, Window.val V i ≤ tauR (Y x) i) ∧
    ∀ x i, i ≠ 0 → force eisD (eisA l) (eisB l) (Y x) i = 0

theorem above_path {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 2)
    (hdet : (Onset.eisM l).det < 0) (hpath : TailPath l) :
    ∃ y : I → ℝ, 0 < y 0 ∧ eight l y 0 ∧ eight l (-y) 0 := by
  have h := all_valid hl hu
  obtain ⟨Y,hc,hk,hz,hv,ht⟩ := hpath
  have hn : (linearization (diag eisD (eisB l)) (eisA l)).det < 0 := by
    rw [det_eq]
    exact hdet
  obtain ⟨y,hy,he⟩ := Tail.root (ι := Fin 8) (A := eisA l) (B := eisB l) (d := eisD)
    d_pos h.normal r_pos r_zero h.col r_pos r_zero
    (row_strict h) hn hc hk hz hv ht
  exact ⟨y,hy,real_solves he,real_solves (opposite he)⟩

theorem unique_bracket :
    ∃ r : ℝ, 11562336601/10000000000 < r ∧ r < 11562336602/10000000000 ∧
    (Onset.eisM r).det = 0 ∧
    (∀ l, 0 ≤ l → (Onset.eisM l).det = 0 → l = r) ∧
    (∀ l, 0 ≤ l → l ≤ r → ∀ x y, eight l x y → x = 0 ∧ y = 0) ∧
    (∀ l, r < l → l ≤ 2 → TailPath l →
      ∃ y : I → ℝ, 0 < y 0 ∧ eight l y 0 ∧ eight l (-y) 0) := by
  obtain ⟨r,hr,hr',hz,hlo,hhi⟩ := Onset.eight_onset
  refine ⟨r,hr,hr',hz,?_,?_,?_⟩
  · intro l hl he
    rcases lt_trichotomy l r with h | h | h
    · exact ((hlo l hl h).ne' he).elim
    · exact h
    · exact ((hhi l h).ne he).elim
  · intro l hl h x y he
    apply below hl (by linarith only [hr',h]) _ he
    rcases h.eq_or_lt with h | h
    · rw [h,hz]
    · exact (hlo l hl h).le
  · intro l h hu
    exact above_path (by linarith only [h,hr]) hu (hhi l h)

#print axioms below
#print axioms above_path
#print axioms unique_bracket
end
end Gap
