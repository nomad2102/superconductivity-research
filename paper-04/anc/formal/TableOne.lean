import CutoffTable
import GridNumbers

/- Nonlinear classification of the other six truncations. The same
   determinant root controls both exclusion and existence. -/
namespace Gap.Grid
open Cutoff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

def OnsetRow (n c : ℕ) [NeZero n] (lo hi : ℝ) : Prop :=
  ∃ r : ℝ, lo < r ∧ r < hi ∧ 0 < r ∧ r < 2 ∧ (M n c r).det = 0 ∧
    (∀ x, 0 ≤ x → x ≤ 2 → (M n c x).det = 0 → x = r) ∧
    (∀ l, 0 ≤ l → l ≤ r → ∀ x y : Fin n → ℝ, solves d (A c l) (B l) x y → x = 0 ∧ y = 0) ∧
    (∀ l, r < l → l ≤ 2 → ∃ u : Fin n → ℝ, 0 < u 0 ∧
      solves d (A c l) (B l) u 0 ∧ solves d (A c l) (B l) (-u) 0)

lemma classify {n c t : ℕ} [NeZero n] {lo hi : ℝ}
    (h : Bracket n c lo hi) (test : LowPass n c t ∧ HighPass n c)
    (hp : 0 ≤ lo) (hhi : hi < point t) (ht : point t ≤ 2) :
    OnsetRow n c lo hi := by
  obtain ⟨r,hl,hu,he,ha,hb⟩ := h
  have ht' := hu.trans hhi
  have hr : 0 < r := hp.trans_lt hl
  have hr' : r < 2 := ht'.trans_le ht
  refine ⟨r,hl,hu,hr,hr',he,?_,?_,?_⟩
  · intro x hx hx' hz
    rcases lt_trichotomy x r with h|h|h
    · exact ((ha x hx h).ne' hz).elim
    · exact h
    · exact ((hb x h hx').ne hz).elim
  · intro l h0 h1 x y hs
    refine low_zero test.1 h0 (h1.trans ht'.le) ?_ hs
    rcases h1.eq_or_lt with h|h
    · rw [h,he]
    · exact (ha l h0 h).le
  · intro l h0 h1
    exact high_pair test.2 (hr.trans h0).le h1 (hb l h0 h1)

theorem onset4C2 : OnsetRow 4 2 (10405374/10000000) (10405375/10000000) :=
  classify bracket4C2 Row4C2.row (by norm_num) (by norm_num [point]) (by norm_num [point])

#print axioms onset4C2

theorem onset8C6 : OnsetRow 8 6 (12033300/10000000) (12033301/10000000) :=
  classify bracket8C6 Row8C6.row (by norm_num) (by norm_num [point]) (by norm_num [point])

#print axioms onset8C6

theorem onset16C2 : OnsetRow 16 2 (12036844/10000000) (12036845/10000000) :=
  classify bracket16C2 Row16C2.row (by norm_num) (by norm_num [point]) (by norm_num [point])

#print axioms onset16C2

theorem onset16C6 : OnsetRow 16 6 (12542634/10000000) (12542635/10000000) :=
  classify bracket16C6 Row16C6.row (by norm_num) (by norm_num [point]) (by norm_num [point])

#print axioms onset16C6

theorem onset32C2 : OnsetRow 32 2 (12170739/10000000) (12170740/10000000) :=
  classify bracket32C2 Row32C2.row (by norm_num) (by norm_num [point]) (by norm_num [point])

#print axioms onset32C2

theorem onset32C6 : OnsetRow 32 6 (12688128/10000000) (12688129/10000000) :=
  classify bracket32C6 Row32C6.row (by norm_num) (by norm_num [point]) (by norm_num [point])

#print axioms onset32C6
end
end Gap.Grid