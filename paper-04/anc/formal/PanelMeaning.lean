import PanelNumbers
import Gap
import Mathlib.Data.Real.Sqrt

/- Arithmetic consequences of the integer checks. Dense products supplying
   the budgets are external. The lag sign, square-root brackets, radii and
   strict row inequalities are proved from the finite records themselves. -/
namespace Gap.Panel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Case} {n m p q x a b k : ℕ} {rs clips : List ℕ}

lemma drop_step (h : drops n p x m = true) (hk : k < m) :
    entry x (k+1) + (if k < n then 2*p else 0) ≤ entry x k := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [drops,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with rfl|hkm
    · exact h.2
    · exact ih h.1 hkm

lemma later (h : drops n p x m = true) (hab : a ≤ b) (hb : b ≤ m) :
    entry x b ≤ entry x a := by
  induction b with
  | zero => obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ b ih =>
    rcases hab.eq_or_lt with he|hlt
    · rw [he]
    · have hs := drop_step h (show b < m by omega)
      have ht := ih (by omega) (by omega)
      omega

lemma lag_margin (h : drops n p x m = true) (ha : a < n) (hab : a < b)
    (hb : b ≤ m) : entry x b + 2*p ≤ entry x a := by
  have h₁ := drop_step h (show a < m by omega)
  rw [if_pos ha] at h₁
  exact (Nat.add_le_add_right (later h hab hb) _).trans h₁

lemma get_mem {l : List ℕ} (h : k < l.length) : l.getD k 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  exact List.getElem_mem l k h

lemma freq_lt (i : Fin c.dim) : c.freq i < c.cutoff := by
  have hb : 0 < c.bands := by unfold Case.bands; split <;> decide
  exact (Nat.div_lt_iff_lt_mul hb).mpr i.isLt

lemma Case.data (hc : c.valid = true) :
    0 < c.cutoff ∧ c.blocks.length = c.bands*c.bands ∧
    (∀ x ∈ c.blocks, drops c.cutoff c.cert.units x (2*c.cutoff-1) = true) ∧
    c.cert.valid c.dim = true := by
  simp only [Case.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  exact ⟨hc.1.1.1,hc.1.1.2,hc.1.2,hc.2⟩

theorem normal_margin (hc : c.valid = true) (i j : Fin c.dim) :
    2 * (c.cert.units : ℤ) ≤ c.B i j := by
  obtain ⟨_,hlen,hblocks,_⟩ := Case.data hc
  have hb : 0 < c.bands := by unfold Case.bands; split <;> decide
  have hidx : i.val % c.bands * c.bands + j.val % c.bands < c.blocks.length := by
    rw [hlen]
    have hi := Nat.mod_lt i.val hb
    have hj := Nat.mod_lt j.val hb
    have h := Nat.mul_le_mul_right c.bands (show (i.val % c.bands).succ ≤ c.bands from hi)
    rw [Nat.succ_mul] at h
    omega
  have h := hblocks (c.block i j) (get_mem hidx)
  have hi := freq_lt i
  have hj := freq_lt j
  have hnear : c.near i j < c.cutoff := by unfold Case.near; omega
  have hfar : c.near i j < c.far i j := by unfold Case.near Case.far; omega
  have hend : c.far i j ≤ 2*c.cutoff - 1 := by unfold Case.far; omega
  have hm := lag_margin h hnear hfar hend
  unfold Case.B
  omega

def row (l : List ℕ) (i : Fin m) := l.getD i.val 0

lemma row_mem (h : rs.length = m) (i : Fin m) : row rs i ∈ rs :=
  get_mem (by rw [h]; exact i.isLt)

lemma row_surj (h : rs.length = m) {r : ℕ} (hr : r ∈ rs) :
    ∃ i : Fin m, row rs i = r := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hr
  refine ⟨⟨i,h ▸ hi⟩,?_⟩
  unfold row
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact he

theorem signed_rows (hc : c.valid = true) (he : c.cert = .zero p rs q clips) :
    0 < p ∧ rs.length = c.dim ∧
    (∀ i : Fin c.dim, let r := row rs i
      Signed.column r + p * Signed.balanceLoss r ≤ Signed.weightedDiag r ∧
      Signed.absSum r + p * Signed.marginLoss r < Signed.twiceDiag r) ∧
    (0 < q → clips.length = c.dim ∧ ∀ i : Fin c.dim, let t := row clips i
      0 < Clip.weight t ∧ Clip.cost t + q * Clip.loss t < Clip.cap t) := by
  have h := (Case.data hc).2.2.2
  rw [he] at h
  simp only [Cert.valid,Signed.valid,Clip.valid,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hp,hl⟩,hr⟩,hc'⟩,ht⟩ := h
  refine ⟨hp,hl,fun i => hr _ (row_mem hl i),fun hq => ?_⟩
  rw [if_neg hq.ne'] at hc'
  exact ⟨hc',fun i => ht _ (row_mem hc' i)⟩

namespace Root
variable {D maxX maxL r : ℕ}

lemma P_pos : (0:ℝ) < P := by norm_num [P]
lemma S_pos : (0:ℝ) < S := by norm_num [S]
def center (r : ℕ) : ℝ := X r / (P:ℝ)
def displacement (r : ℕ) : ℝ := H r / ((S:ℝ)*(P:ℝ)^3)
def lip (D r : ℕ) : ℝ :=
  Q r / ((S:ℝ)*(P:ℝ)^4) + U r / ((S:ℝ)*(P:ℝ)^2*D)

lemma abs_center (r : ℕ) : |center r| = V r / (P:ℝ) := by
  unfold center X
  rw [abs_div,abs_of_pos P_pos]
  split <;> simp

lemma escape (hD : 0 < (D:ℝ)) (h : P < D * V r) : 1/(D:ℝ) < |center r| := by
  rw [abs_center,div_lt_div_iff hD P_pos,one_mul,mul_comm]
  exact_mod_cast h

lemma valid_row (h : valid D maxX maxL r = true) :
    (T r)^2 * (P^2 + (V r)^2) ≤ P^4 ∧
    P^4 < (T r + 1)^2 * (P^2 + (V r)^2) ∧
    V r ≤ maxX ∧ lhs D r ≤ maxL := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

lemma bracket (h : valid D maxX maxL r = true) :
    (T r:ℝ)/P ≤ 1 / Real.sqrt (1 + (center r)^2) ∧
    1 / Real.sqrt (1 + (center r)^2) < ((T r:ℝ) + 1)/P := by
  obtain ⟨hl,hu,_,_⟩ := valid_row h
  have hp := P_pos
  have hx := abs_center r
  have hsq : (center r)^2 = ((V r:ℝ)/P)^2 := by rw [← hx,sq_abs]
  have hs : 0 < 1 + (center r)^2 := by positivity
  have ht : 0 < Real.sqrt (1 + (center r)^2) := Real.sqrt_pos.mpr hs
  have hp2 : 0 < (P:ℝ)^2 := sq_pos_of_pos hp
  have hden : 0 < (P:ℝ)^2 + (V r:ℝ)^2 := by positivity
  have he : (1 / Real.sqrt (1 + (center r)^2))^2 =
      (P:ℝ)^2 / ((P:ℝ)^2 + (V r:ℝ)^2) := by
    rw [div_pow,one_pow,Real.sq_sqrt hs.le,hsq,div_pow]
    rw [show 1 + (V r:ℝ)^2 / (P:ℝ)^2 = ((P:ℝ)^2 + (V r:ℝ)^2) / (P:ℝ)^2 by
      rw [add_div, div_self hp2.ne']]
    rw [one_div,inv_div]
  have ht' : 0 ≤ 1 / Real.sqrt (1 + (center r)^2) := by positivity
  constructor
  · have ha : ((T r:ℝ)/P)^2 ≤ (1 / Real.sqrt (1 + (center r)^2))^2 := by
      rw [he,div_pow,div_le_div_iff hp2 hden]
      have h' : (T r:ℝ)^2 * ((P:ℝ)^2 + (V r:ℝ)^2) ≤ (P:ℝ)^4 := by exact_mod_cast hl
      exact h'.trans_eq (by ring)
    have hh := Real.sqrt_le_sqrt ha
    rwa [Real.sqrt_sq (by positivity : 0 ≤ (T r:ℝ)/P),Real.sqrt_sq ht'] at hh
  · have ha : (1 / Real.sqrt (1 + (center r)^2))^2 < (((T r:ℝ)+1)/P)^2 := by
      rw [he,div_pow,div_lt_div_iff hden hp2]
      have h' : (P:ℝ)^4 < ((T r:ℝ)+1)^2 * ((P:ℝ)^2 + (V r:ℝ)^2) := by exact_mod_cast hu
      rw [show (P:ℝ)^2 * (P:ℝ)^2 = (P:ℝ)^4 by ring]
      exact h'
    apply lt_of_not_ge
    intro hge
    rw [sq (1 / Real.sqrt (1 + (center r)^2)),sq (((T r:ℝ)+1)/P)] at ha
    exact ha.not_le (mul_self_le_mul_self (by positivity) hge)

lemma budget (hD : 0 < (D:ℝ)) (h : lhs D r < rhs D) :
    0 ≤ displacement r ∧ 0 ≤ lip D r ∧
    displacement r + lip D r * (1/(D:ℝ)) < 1/(D:ℝ) := by
  have hp := P_pos
  have hs := S_pos
  have ht : (D:ℝ)^2 * P * H r + (D:ℝ) * Q r + (P:ℝ)^2 * U r < (D:ℝ) * S * (P:ℝ)^4 := by
    unfold lhs rhs at h
    exact_mod_cast h
  unfold displacement lip
  refine ⟨by positivity,by positivity,?_⟩
  apply (mul_lt_mul_iff_of_pos_left (show 0 < (D:ℝ)^2 * S * (P:ℝ)^4 by positivity)).mp
  refine lt_of_eq_of_lt ?_ (ht.trans_eq ?_)
  · field_simp; ring
  · field_simp; ring

theorem root_rows (hc : c.valid = true) (he : c.cert = .root D maxX maxL rs) :
    10000000 ≤ D ∧ rs.length = c.dim ∧
    (∃ i : Fin c.dim, 1/(D:ℝ) < |center (row rs i)|) ∧
    (∀ i : Fin c.dim, let t := row rs i
      0 ≤ displacement t ∧ 0 ≤ lip D t ∧
      displacement t + lip D t * (1/(D:ℝ)) < 1/(D:ℝ)) ∧
    (∀ i : Fin c.dim, let t := row rs i
      (T t:ℝ)/P ≤ 1 / Real.sqrt (1 + (center t)^2) ∧
      1 / Real.sqrt (1 + (center t)^2) < ((T t:ℝ)+1)/P) := by
  have h := (Case.data hc).2.2.2
  rw [he] at h
  simp only [Cert.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hD,hl⟩,he'⟩,hL⟩,⟨t,ht,ht'⟩⟩,_⟩,hv⟩ := h
  have hd : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  obtain ⟨i,hi⟩ := row_surj hl ht
  refine ⟨hD,hl,⟨i,?_⟩,?_,fun j => bracket (hv _ (row_mem hl j))⟩
  · rw [hi]
    exact escape hd (by rw [ht']; exact he')
  · intro j
    exact budget hd (((valid_row (hv _ (row_mem hl j))).2.2.2).trans_lt hL)

end Root

#print axioms normal_margin
#print axioms signed_rows
#print axioms Root.bracket
#print axioms Root.budget
#print axioms Root.root_rows

end
end Gap.Panel
