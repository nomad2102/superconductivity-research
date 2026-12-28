import SeparationExample
import SeparationForm
import PivotBox

/- Uniform outward-rounded bounds over each closed interval. -/
namespace Gap.Separation
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n m : ℕ} {l : ℝ} {s r : Step} {t z : I → ℝ}

lemma point_nonneg (n : ℕ) : 0 ≤ point n := by unfold point; positivity

lemma interpolate (hn : point n ≤ l) (hm : l ≤ point m) (hnm : point n < point m) :
    ∃ u, 0 ≤ u ∧ u ≤ 1 ∧ l = mix u (point n) (point m) := by
  let d := point m - point n
  have hd : 0 < d := sub_pos.mpr hnm
  refine ⟨(l - point n) / d, div_nonneg (sub_nonneg.mpr hn) hd.le,
    (div_le_one hd).mpr (sub_le_sub hm le_rfl), ?_⟩
  unfold mix
  have h : ((l - point n) / d) * (point m - point n) = l - point n :=
    div_mul_cancel₀ _ hd.ne'
  linarith only [h]

lemma b_mono {a b : ℝ} (hab : a ≤ b) (i j : I) : eisB a i j ≤ eisB b i j := by
  have he : eisB b i j - eisB a i j = eisB (b-a) i j := by unfold eisB eisLag; ring
  exact sub_nonneg.mp (he.symm ▸ b_nonneg (sub_nonneg.mpr hab) i j)

def envelope (n m : ℕ) (i j : I) :=
  max |eisA (point n) i j| |eisA (point m) i j|

lemma a_bound (hn : point n ≤ l) (hm : l ≤ point m) (hnm : point n < point m)
    (i j : I) : |eisA l i j| ≤ envelope n m i j := by
  obtain ⟨u, h, h', rfl⟩ := interpolate hn hm hnm
  rw [mix_a]
  unfold mix
  refine (abs_add _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h'), abs_of_nonneg h]
  have hx : |eisA (point n) i j| ≤ envelope n m i j := le_max_left _ _
  have hy : |eisA (point m) i j| ≤ envelope n m i j := le_max_right _ _
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h'))
    (mul_le_mul_of_nonneg_left hy h)).trans_eq ?_
  ring

lemma cap_mul (x : I → ℤ) (j : I) : (grid : ℝ) * cap x j = vec x j :=
  mul_div_cancel₀ _ grid_pos.ne'

lemma cost_cast (n m : ℕ) (s : Step) (i : I) :
    (cost n m s i : ℝ) =
      (common : ℝ) * grid * applyRow (envelope n m) (cap s.x) i := by
  unfold cost applyRow envelope
  rw [sum8_cast, mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Int.cast_mul, Int.cast_max, Int.cast_abs, Int.cast_abs, cast_a, cast_a,
    abs_mul, abs_mul, abs_of_pos common_pos, ← mul_max_of_nonneg _ _ common_pos.le]
  change _ * vec s.x j = _
  rw [← cap_mul]
  ring

lemma denom_cast (n : ℕ) (s : Step) (i : I) :
    (denom n s i : ℝ) = (common : ℝ) * grid *
      (eisD i + applyRow (eisB (point n)) (cap s.lo) i) := by
  unfold denom applyRow eisD
  rw [Int.cast_add, sum8_cast, mul_add (↑common * ↑grid : ℝ), mul_sum]
  congr 1
  · push_cast
    rfl
  · refine sum_congr rfl (fun j _ => ?_)
    rw [Int.cast_mul, cast_b]
    change _ * vec s.lo j = _
    rw [← cap_mul]
    ring

lemma budget (hs : StepOK n m s r) (i : I) :
    applyRow (envelope n m) (cap s.x) i ≤
      (eisD i + applyRow (eisB (point n)) (cap s.lo) i) * cap r.g i := by
  have h : (grid : ℝ) * cost n m s i ≤ (denom n s i : ℝ) * vec r.g i := by
    unfold vec
    exact_mod_cast (hs i).2.2.2.1
  rw [cost_cast, denom_cast, ← cap_mul] at h
  apply (mul_le_mul_iff_of_pos_left (mul_pos (mul_pos common_pos grid_pos) grid_pos)).mp
  linarith only [h]

def Valid (t z : I → ℝ) (s : Step) :=
  ∀ j, 0 ≤ cap s.lo j ∧ cap s.lo j ≤ t j ∧ t j * z j ≤ cap s.x j

structure Input (l : ℝ) (t z : I → ℝ) : Prop where
  ht : ∀ i, 0 < t i
  hz : ∀ i, 0 ≤ z i
  unit : ∀ i, (t i)^2 * (1 + (z i)^2) = 1
  row : ∀ i, (eisD i + applyRow (eisB l) t i) * z i ≤
    ∑ j, |eisA l i j| * (t j * z j)

lemma initial (h : Input l t z) : Valid t z zeroBox := by
  intro j
  have ht := h.ht j
  simp only [zeroBox, cap, vec, Int.cast_zero, zero_div, div_self grid_pos.ne']
  exact ⟨le_rfl, ht.le, by
    nlinarith only [h.unit j, sq_nonneg (t j), sq_nonneg (t j * z j - 1)]⟩

lemma advance (hn : point n ≤ l) (hm : l ≤ point m) (hnm : point n < point m)
    (h : Input l t z) (hv : Valid t z s) (hs : StepOK n m s r) (i : I) :
    z i ≤ cap r.g i := by
  have hb := b_nonneg (point_nonneg n)
  have hr : 0 ≤ applyRow (eisB (point n)) (cap s.lo) i :=
    sum_nonneg fun j _ => mul_nonneg (hb i j) (hv j).1
  apply (mul_le_mul_iff_of_pos_left (add_pos_of_pos_of_nonneg (d_pos i) hr)).mp
  calc
    _ ≤ (eisD i + applyRow (eisB l) t i) * z i := by
      refine mul_le_mul_of_nonneg_right (add_le_add le_rfl (sum_le_sum ?_)) (h.hz i)
      exact fun j _ => mul_le_mul (b_mono hn i j) (hv j).2.1 (hv j).1
        (b_nonneg ((point_nonneg n).trans hn) i j)
    _ ≤ ∑ j, |eisA l i j| * (t j * z j) := h.row i
    _ ≤ applyRow (envelope n m) (cap s.x) i := by
      refine sum_le_sum fun j _ => mul_le_mul (a_bound hn hm hnm i j)
        (hv j).2.2 (mul_nonneg (h.ht j).le (h.hz j))
        ((abs_nonneg _).trans (a_bound hn hm hnm i j))
    _ ≤ _ := budget hs i

lemma tighten (h : Input l t z) (hs : StepOK n m s r)
    (hu : ∀ i, z i ≤ cap r.g i) : Valid t z r := by
  intro i
  obtain ⟨_,hlo,hx,_,h1,h2⟩ := hs i
  have hv : 0 ≤ cap r.lo i := div_nonneg (by unfold vec; exact_mod_cast hlo) grid_pos.le
  have hw : 0 ≤ cap r.x i := div_nonneg (by unfold vec; exact_mod_cast hx) grid_pos.le
  have hg := grid_pos
  refine ⟨hv, Pivot.box_transfer (h.ht i) (h.hz i) (h.unit i) (hu i) hv hw ?_ ?_⟩
  · have h1' : (vec r.lo i)^2 * ((grid : ℝ)^2 + (vec r.g i)^2) ≤ (grid : ℝ)^4 := by
      unfold vec
      exact_mod_cast h1
    unfold cap
    field_simp
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hg) (sq_pos_of_pos hg))]
    linarith only [h1']
  · have h2' : (vec r.g i)^2 * (grid : ℝ)^2 ≤
        (vec r.x i)^2 * ((grid : ℝ)^2 + (vec r.g i)^2) := by
      unfold vec
      exact_mod_cast h2
    unfold cap
    field_simp
    rw [le_div_iff₀ (mul_pos (sq_pos_of_pos hg) (sq_pos_of_pos hg)), ← mul_assoc,
      div_mul_cancel₀ _ (sq_pos_of_pos hg).ne']
    exact h2'

theorem enclosure (hn : point n ≤ l) (hm : l ≤ point m) (hnm : point n < point m)
    (h : Input l t z) (steps : List Step)
    (hc : chain n m zeroBox (steps ++ [r]) = true) (i : I) :
    z i ≤ cap r.g i := by
  suffices ∀ s, Valid t z s → chain n m s (steps ++ [r]) = true → z i ≤ cap r.g i from
    this zeroBox (initial h) hc
  clear hc
  induction steps with
  | nil =>
    intro s hv hcheck
    simp only [List.nil_append, chain, Bool.and_true, decide_eq_true_eq] at hcheck
    exact advance hn hm hnm h hv hcheck i
  | cons r' rest ih =>
    intro s hv hcheck
    simp only [List.cons_append, chain, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have hstep := hcheck.1
    exact ih r' (tighten h hstep (advance hn hm hnm h hv hstep)) hcheck.2

#print axioms advance
#print axioms enclosure
end
end Gap.Separation
