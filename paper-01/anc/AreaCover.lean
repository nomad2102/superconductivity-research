import AreaError
import AreaSecant
import AreaInteger
namespace Area
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def limitQ (f : ℕ → ℝ) (c : ℝ) :=
  ∀ (n : ℕ) (y : ℕ → ℝ), form f n y ≤ c * energy n y

def envelope (u : ℕ → ℝ) (c : ℝ) :=
  ∀ f : ℕ → ℝ, (∀ j, 0 < j → 0 ≤ f j) → (∀ j, 0 < j → f j ≤ u j) → limitQ f c

lemma plusErr (f g : ℕ → ℝ) (n : ℕ) (y : ℕ → ℝ) :
    form (fun j => f j - g j) n y = form f n y - form g n y := by
  simpa [sub_eq_add_neg] using form_lcomb f g 1 (-1) n y

theorem interpolate {x a b A B c : ℝ} (ha : 0 ≤ a)
    (hax : a ≤ x) (hxb : x ≤ b) (hab : a < b) (hA : envelope (line a) A)
    (hB : envelope (line b) B) (h : max A B + 4*(b-a)^2 ≤ c) :
    envelope (line x) c := by
  intro f hf hfu n y
  let r (j : ℕ) := if j = 0 then 0 else f j / line x j
  have hr (j : ℕ) : 0 ≤ r j ∧ r j ≤ 1 := by
    by_cases hz : j = 0
    · simp [r,hz]
    have hj : 0 < j := by omega
    have hl := line_pos (ha.trans hax) j
    simp only [r,if_neg hz]
    refine ⟨div_nonneg (hf j hj) hl,?_⟩
    rcases hl.eq_or_lt with hi|hi
    · rw [← hi, div_zero]; norm_num
    exact (div_le_one hi).mpr (hfu j hj)
  have he (j : ℕ) (hj : 0 < j) : f j = r j * line x j := by
    simp only [r,if_neg (Nat.ne_of_gt hj)]
    by_cases hz : line x j = 0
    · rw [hz,mul_zero]
      exact le_antisymm ((hfu j hj).trans_eq hz) (hf j hj)
    rw [div_mul_cancel₀ _ hz]
  let g (z : ℝ) (j : ℕ) := r j * line z j
  have hg (z C : ℝ) (hz : 0 ≤ z) (hh : envelope (line z) C) :
      form (g z) n y ≤ C * energy n y :=
    hh (g z) (fun j _ => mul_nonneg (hr j).1 (line_pos hz j))
      (fun j _ => mul_le_of_le_one_left (line_pos hz j) (hr j).2) n y
  let s := (b-x)/(b-a)
  let t := (x-a)/(b-a)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr hab.le)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hab.le)
  have hst : s+t = 1 := by
    dsimp [s,t]
    rw [← add_div,show b-x+(x-a)=b-a by ring, div_self (sub_pos.mpr hab).ne']
  let q (j : ℕ) := s*g a j + t*g b j
  have hq : form q n y ≤ max A B * energy n y := by
    dsimp only [q]
    rw [form_lcomb]
    have m := en_nonneg n y
    have aa := (hg a A ha hA).trans (mul_le_mul_of_nonneg_right (le_max_left A B) m)
    have bb := (hg b B (ha.trans hab.le) hB).trans (mul_le_mul_of_nonneg_right (le_max_right A B) m)
    apply (add_le_add (mul_le_mul_of_nonneg_left aa hs) (mul_le_mul_of_nonneg_left bb ht)).trans
    rw [← add_mul,hst,one_mul]
  have heq : ∀ j, 0 < j → |f j - q j| ≤ ((b-a)^2/2)/(j:ℝ)^2 := by
    intro j hj
    rw [he j hj,show r j * line x j - q j =
      r j * (line x j - (s*line a j + t*line b j)) by dsimp [q,g]; ring,
      abs_mul,abs_of_nonneg (hr j).1]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hr j).2) (secant ha hax hxb hab j hj)
  have herr := form_error (f := fun j => f j - q j) (by positivity : 0 ≤ (b-a)^2/2) heq n y
  rw [plusErr] at herr
  linarith only [hq,herr,mul_le_mul_of_nonneg_right h (en_nonneg n y)]

def pt (X : ℕ) : ℝ := X / (grid:ℝ)
def cap (K : ℕ) : ℝ := K / (scale:ℝ)

lemma link_le {X Y K : ℕ} (hXY : X ≤ Y)
    (h : K + 4000000000*(Y-X)^2 ≤ capInt) :
    cap K + 4 * (pt Y - pt X)^2 ≤ 0.725293212 := by
  have hh : (K:ℝ) + 4000000000 * ((Y-X:ℕ):ℝ)^2 ≤ (capInt:ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub hXY] at hh
  norm_num [capInt,grid,scale,pt,cap] at hh ⊢
  linarith only [hh]

theorem glue (nodes : ∀ (v : Witness) X, atGrid v X = true →
    envelope (line (pt X)) (cap v.K)) (tree : Cover) (x : ℝ) {X Y : ℕ}
    (h : tree.ok X Y = true) (hX : pt X ≤ x) (hY : x ≤ pt Y) :
    envelope (line x) 0.725293212 := by
  induction tree generalizing X Y with
  | join m l r il ir =>
    simp only [Cover.ok,Bool.and_eq_true] at h
    rcases le_total x (pt m) with hl|hr
    · exact il h.1 hX hl
    exact ir h.2 hr hY
  | leaf a b v w =>
    simp only [Cover.ok,linkOK,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl,rfl⟩,hv⟩,hw⟩,hab,hh⟩ := h
    have hl : pt a < pt b := by
      unfold pt
      exact div_lt_div_of_pos_right (by exact_mod_cast hab) (by norm_num [grid])
    refine interpolate (by unfold pt; positivity) hX hY hl (nodes v a hv) (nodes w b hw) ?_
    rw [← max_add_add_right]
    exact max_le (link_le hab.le (le_trans (Nat.add_le_add_right (le_max_left _ _) _) hh))
      (link_le hab.le (le_trans (Nat.add_le_add_right (le_max_right _ _) _) hh))

#print axioms glue
end
end Area
