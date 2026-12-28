import CutoffModel
import Cofactor
import Window

/- A determinant sign test independent of the matrix dimension.  The
   normalized row of the adjugate pairs every trial vector with det M
   divided by a positive cofactor. A normalized right kernel vector at
   any zero is enclosed using the tail rows. -/
namespace Gap.Cutoff
open Finset Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {n : ℕ} [NeZero n]
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def mv (m : Mat n) (v : Vec n) (i : Fin n) : ℝ := ∑ j, m i j * v j
def pair (u v : Vec n) : ℝ := ∑ i, u i * v i
def cap (p v : Vec n) : ℝ := ∑ i, if i = 0 then v i else |v i| * p i
def co (m : Mat n) : ℝ := m.adjugate 0 0
def left (m : Mat n) (i : Fin n) : ℝ := m.adjugate 0 i / co m
def rightNull (m : Mat n) (i : Fin n) : ℝ := m.adjugate i 0 / co m

structure Control (m : Mat n) (p : Vec n) : Prop where
  pos : 0 < co m
  bound : ∀ i, |left m i| ≤ p i

lemma pair_le {m : Mat n} {p : Vec n} (h : Control m p) (v : Vec n) :
    pair (left m) v ≤ cap p v := by
  apply sum_le_sum
  intro i _
  by_cases hi : i = 0
  · subst i
    rw [if_pos rfl, left, show m.adjugate 0 0 = co m from rfl, div_self h.pos.ne', one_mul]
  rw [if_neg hi]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (h.bound i) (abs_nonneg _)

lemma left_col (m : Mat n) (j : Fin n) :
    (∑ i, left m i * m i j) = if j = 0 then m.det / co m else 0 := by
  simp only [left, div_mul_eq_mul_div, ← sum_div]
  rw [← Matrix.mul_apply, adjugate_mul, smul_apply, smul_eq_mul, one_apply]
  by_cases hj : j = 0
  · simp [hj]
  · simp [hj,Ne.symm hj]

lemma paired (m : Mat n) (v : Vec n) :
    pair (left m) (mv m v) = m.det / co m * v 0 := by
  unfold mv pair
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, left_col]
  simp [ite_mul]

lemma kernel {m : Mat n} (hz : m.det = 0) (i : Fin n) : mv m (rightNull m) i = 0 := by
  simp only [mv,rightNull, ← mul_div_assoc, ← sum_div]
  rw [← Matrix.mul_apply, mul_adjugate, hz]
  simp

lemma control {c : ℕ} {t : ℝ} {p : Vec n}
    (hp : ∀ i, 0 < p i) (hp0 : p 0 = 1)
    (hD : ∀ i : Fin n, 0 < Gap.diag d (B t) i)
    (hcol : ∀ j, j ≠ 0 → (∑ i, |A c t i j| * p i) < Gap.diag d (B t) j * p j) :
    Control (M n c t) p := by
  have hpos : 0 < co (M n c t) := Cofactor.positive hD hp hp0 hcol
  refine ⟨hpos, Pivot.left_bound (α := (M n c t).det / co (M n c t)) hp hp0 hcol
    (div_self hpos.ne') ?_⟩
  intro j
  rw [← left_col]
  simp only [M, Matrix.of_apply, mul_sub, mul_ite, mul_zero, sum_sub_distrib,
    sum_ite_eq', mem_univ, if_true]
  rw [mul_comm (Gap.diag _ _ _)]
  rfl

def Encloses (c : ℕ) (t : ℝ) (q v : Vec n) : Prop :=
  ∀ i, i ≠ 0 → (∑ j, |A c t i j| * q j) + |mv (M n c t) v i| < Gap.diag d (B t) i * q i

theorem close_kernel {c : ℕ} {t : ℝ} {q v : Vec n}
    (hz : (M n c t).det = 0) (hc : 0 < co (M n c t))
    (hq : ∀ i, 0 < q i) (hv : v 0 = 1) (h : Encloses c t q v)
    (j : Fin n) : |rightNull (M n c t) j - v j| ≤ q j := by
  let m := M n c t
  let w := fun i => rightNull m i - v i
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun l => |w l| / q l)
    ⟨(0 : Fin n), mem_univ _⟩
  let a := |w i| / q i
  have ha (l : Fin n) : |w l| ≤ q l * a := by
    rw [mul_comm]
    exact (div_le_iff₀ (hq l)).mp (hi l (mem_univ _))
  suffices a ≤ 1 from (ha j).trans (mul_le_of_le_one_right (hq j).le this)
  by_contra! he
  have hi0 : i ≠ 0 := by
    rintro rfl
    have h0 : w 0 = 0 := sub_eq_zero.mpr ((div_self hc.ne').trans hv.symm)
    have heq : a = 0 := by simp [a,h0]
    linarith
  have heq : mv m w i = -mv m v i := by
    have hd : mv m w i = mv m (rightNull m) i - mv m v i := by
      simp only [mv,w,mul_sub,sum_sub_distrib]
    rw [hd,kernel hz,zero_sub]
  have ha' : q i * a = |w i| := by rw [mul_comm]; exact div_mul_cancel₀ _ (hq i).ne'
  have hl : Gap.diag d (B t) i * w i = (∑ j, A c t i j * w j) - mv m v i := by
    have hu : mv m w i = Gap.diag d (B t) i * w i - ∑ j, A c t i j * w j := by
      simp [mv,m,M,sub_mul,ite_mul,sum_sub_distrib,Gap.diag]
    rw [hu] at heq
    linarith
  apply (lt_irrefl (Gap.diag d (B t) i * |w i|))
  calc
    _ ≤ |Gap.diag d (B t) i * w i| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
    _ ≤ |∑ j, A c t i j * w j| + |mv m v i| := by rw [hl]; exact abs_sub _ _
    _ ≤ (∑ j, |A c t i j| * q j) * a + |mv m v i| * a := by
      refine add_le_add ((abs_sum_le_sum_abs _ _).trans ?_)
        (le_mul_of_one_le_right (abs_nonneg _) he.le)
      rw [sum_mul]
      exact sum_le_sum fun j _ => by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (ha j) (abs_nonneg _)
    _ < _ := by
      rw [← add_mul]
      have hs := mul_lt_mul_of_pos_right (h i hi0) (zero_lt_one.trans he)
      rw [mul_assoc (Gap.diag d (B t) i), ha'] at hs
      exact hs

#print axioms control
#print axioms close_kernel
end
end Gap.Cutoff


namespace Gap.Cutoff
open Matrix Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {n : ℕ} [NeZero n] {c : ℕ}

def Bracket (n c : ℕ) (lo hi : ℝ) : Prop :=
  ∃ r : ℝ, lo < r ∧ r < hi ∧ (M n c r).det = 0 ∧
    (∀ x, 0 ≤ x → x < r → 0 < (M n c x).det) ∧
    (∀ x, r < x → x ≤ 2 → (M n c x).det < 0)

def grad (n : ℕ) : Mat n := Matrix.of fun i j => (slope n i j : ℝ) / S
def err (p q : Vec n) : ℝ := ∑ i, (∑ j, |grad n i j| * q j) * p i
def tangent (c : ℕ) (x : ℝ) (v w : Vec n) : Vec n := mv (grad n) v + mv (M n c x) w

lemma line (hn : n ≤ 32) (c : ℕ) (x y : ℝ) (i j : Fin n) :
    M n c x i j = M n c y i j + (x-y) * grad n i j := by
  have hs : (S : ℝ) ≠ 0 := by norm_num [S]
  have h (t : ℝ) : (S : ℝ)*M n c t i j = (base c i j : ℝ) + t*slope n i j :=
    congrArg (fun m : Mat n => m i j) (scale_pencil hn c t)
  apply mul_left_cancel₀ hs
  rw [h, mul_add, h, grad, of_apply]
  field_simp
  ring

lemma mv_line (hn : n ≤ 32) (c : ℕ) (x y : ℝ) (v : Vec n) (i : Fin n) :
    mv (M n c x) v i = mv (M n c y) v i + (x-y)*mv (grad n) v i := by
  unfold mv
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [line hn c x y, add_mul, mul_assoc]

lemma slope_neg {x : ℝ} {v w u p q : Vec n}
    (h : Control (M n c x) p) (hw : w 0 = 0)
    (hc : ∀ i, |u i - v i| ≤ q i)
    (hs : cap p (tangent c x v w) + err p q < 0) :
    pair (left (M n c x)) (mv (grad n) u) < 0 := by
  let m := M n c x
  have he : pair (left m) (mv (grad n) u) = pair (left m) (tangent c x v w) +
      pair (left m) (mv (grad n) (u - v)) := by
    have hz : pair (left m) (mv m w) = 0 := by rw [paired,hw,mul_zero]
    have hv : mv (grad n) (u-v) = mv (grad n) u - mv (grad n) v := by
      funext i
      simp [mv,mul_sub,sum_sub_distrib]
    rw [hv]
    change _ = pair (left m) (mv (grad n) v + mv m w) + _
    simp only [pair,Pi.add_apply,Pi.sub_apply,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at *
    linarith only [hz]
  rw [he]
  refine lt_of_le_of_lt (add_le_add (pair_le h _) ?_) hs
  apply sum_le_sum
  intro i _
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_comm]
  refine mul_le_mul ((abs_sum_le_sum_abs _ _).trans ?_) (h.bound i)
    (abs_nonneg _) (sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans (hc j)))
  exact sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc j) (abs_nonneg _)

lemma scaled_secant (hn : n ≤ 32) (c : ℕ) {r : ℝ}
    (hz : (M n c r).det = 0) (hr : 0 < co (M n c r)) (x : ℝ) :
    (M n c x).det / co (M n c x) =
      (x-r) * pair (left (M n c x)) (mv (grad n) (rightNull (M n c r))) := by
  let u := rightNull (M n c r)
  have hu : u 0 = 1 := div_self hr.ne'
  have he := paired (M n c x) u
  rw [hu,mul_one] at he
  rw [← he]
  unfold pair
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mv_line hn c x r,show mv (M n c r) u i = 0 from kernel hz i,zero_add,mul_left_comm]
  
theorem crossing (hn : n ≤ 32) {lo hi : ℝ} {p q v u w : Vec n}
    (hlo : 0 ≤ lo) (hlt : lo < hi) (hhi : hi ≤ 2)
    (hq : ∀ i, 0 < q i) (hv : v 0 = 1) (hu : u 0 = 1) (hw : w 0 = 0)
    (hcontrol : ∀ x, 0 ≤ x → x ≤ 2 → Control (M n c x) p)
    (hbox : ∀ r, lo ≤ r → r ≤ hi → Encloses c r q v)
    (hslope : ∀ x, 0 ≤ x → x ≤ 2 → cap p (tangent c x v w) + err p q < 0)
    (hl : cap p (-mv (M n c lo) v) < 0) (hh : cap p (mv (M n c hi) u) < 0) :
    Bracket n c lo hi := by
  have hL := hcontrol lo hlo (hlt.le.trans hhi)
  have hH := hcontrol hi (hlo.trans hlt.le) hhi
  have hpos : 0 < (M n c lo).det := by
    have he := lt_of_le_of_lt (pair_le hL _) hl
    have hn' (z v : Vec n) : pair z (-v) = -pair z v := by simp [pair,mul_neg]
    rw [hn', paired, hv, mul_one, neg_lt_zero] at he
    simpa only [zero_mul] using (lt_div_iff hL.pos).mp he
  have hneg : (M n c hi).det < 0 := by
    have he := lt_of_le_of_lt (pair_le hH _) hh
    rw [paired,hu,mul_one] at he
    simpa only [zero_mul] using (div_lt_iff hH.pos).mp he
  have hcont : Continuous fun x => (M n c x).det := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    have he : (fun x => M n c x i j) = fun x => M n c 0 i j + (x-0)*grad n i j :=
      funext fun x => line hn c x 0 i j
    rw [he]
    exact continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)
  obtain ⟨r,⟨hra,hrb⟩,hz⟩ := intermediate_value_Icc' hlt.le hcont.continuousOn
    (show (0:ℝ) ∈ Set.Icc (M n c hi).det (M n c lo).det from ⟨hneg.le,hpos.le⟩)
  have h0 := hlo.trans hra
  have h2 := hrb.trans hhi
  have hcr := (hcontrol r h0 h2).pos
  have hc := close_kernel hz hcr hq hv (hbox r hra hrb)
  refine ⟨r,hra.lt_of_ne (by rintro rfl; exact hpos.ne' hz),
    hrb.lt_of_ne (by rintro rfl; exact hneg.ne hz),hz,?_,?_⟩
  · intro x hx hxr
    have hx2 := hxr.le.trans h2
    have ha := hcontrol x hx hx2
    have hb := slope_neg ha hw hc (hslope x hx hx2)
    suffices hc : 0 < (M n c x).det / co (M n c x) from by
      simpa only [zero_mul] using (lt_div_iff ha.pos).mp hc
    rw [scaled_secant hn c hz hcr]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hxr) hb
  · intro x hrx hx2
    have hx := h0.trans hrx.le
    have ha := hcontrol x hx hx2
    have hb := slope_neg ha hw hc (hslope x hx hx2)
    suffices hc : (M n c x).det / co (M n c x) < 0 from by
      simpa only [zero_mul] using (div_lt_iff ha.pos).mp hc
    rw [scaled_secant hn c hz hcr]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hrx) hb

#print axioms crossing
end
end Gap.Cutoff




/- It suffices to verify the global comparisons at 0 and 2 and the
   enclosure at the two bracket endpoints. -/
namespace Gap.Cutoff
open Finset
open Window (mix mix_lt mix_le mix_add mix_id mix_mul mul_mix mix_sub const_add_mix)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {n : ℕ} [NeZero n] {c : ℕ} {a b x s : ℝ} {p v w q : Vec n}

lemma blend (hab : a < b) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ s : ℝ, s ∈ Set.Icc (0:ℝ) 1 ∧ mix s a b = x := by
  have hd := sub_pos.mpr hab
  refine ⟨(x-a)/(b-a), ⟨div_nonneg (sub_nonneg.mpr ha) hd.le,
    (div_le_one hd).mpr (by linarith)⟩, ?_⟩
  unfold mix
  field_simp
  ring

lemma mix_all (s : ℝ) (a b : Vec n) :
    ∑ i, mix s (a i) (b i) = mix s (∑ i, a i) (∑ i, b i) := by
  unfold mix
  rw [sum_add_distrib,← mul_sum,← mul_sum]

lemma abs_mix (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b : ℝ) :
    |mix s a b| ≤ mix s |a| |b| := by
  unfold mix
  refine (abs_add _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]

lemma weighted (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b v : Vec n) (hv : ∀ i, 0 < v i) :
    (∑ i, |mix s (a i) (b i)| * v i) ≤
      mix s (∑ i, |a i| * v i) (∑ i, |b i| * v i) := by
  rw [← mix_all]
  exact sum_le_sum fun i _ => by
    rw [← mix_mul]
    exact mul_le_mul_of_nonneg_right (abs_mix hs _ _) (hv i).le

lemma affineA (c : ℕ) (s a b : ℝ) (i j : Fin n) :
    A c (mix s a b) i j = mix s (A c a i j) (A c b i j) := by
  unfold A eisLag mix
  ring

lemma affineB (s a b : ℝ) (i j : Fin n) :
    B (mix s a b) i j = mix s (B a i j) (B b i j) := by
  unfold B eisLag mix
  ring

lemma affineD (s a b : ℝ) (i : Fin n) :
    diag d (B (mix s a b)) i = mix s (diag d (B a) i) (diag d (B b) i) := by
  unfold diag
  simp_rw [affineB,mix_all,const_add_mix]

lemma affineM (c : ℕ) (s a b : ℝ) (i j : Fin n) :
    M n c (mix s a b) i j = mix s (M n c a i j) (M n c b i j) := by
  simp only [M,Matrix.of_apply,affineA,affineB,mix_all,const_add_mix]
  by_cases he : i = j
  · simp only [he,if_true,mix_sub]
  simp only [if_neg he]
  unfold mix
  ring

lemma affineMV (c : ℕ) (s a b : ℝ) (v : Vec n) (i : Fin n) :
    mv (M n c (mix s a b)) v i = mix s (mv (M n c a) v i) (mv (M n c b) v i) := by
  unfold mv
  simp_rw [affineM,mix_mul,mix_all]

structure Global (c : ℕ) (t : ℝ) (p q v w : Vec n) : Prop where
  mass : ∀ i : Fin n, 0 < diag d (B t) i
  col : ∀ j, j ≠ 0 → (∑ i, |A c t i j| * p i) < diag d (B t) j * p j
  slope : cap p (tangent c t v w) + err p q < 0

lemma global_mix (hp : ∀ i, 0 < p i)
    (ha : Global c a p q v w) (hb : Global c b p q v w)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : Global c (mix s a b) p q v w := by
  constructor
  · intro i
    rw [affineD, ← mix_id s 0]
    exact mix_lt hs (ha.mass i) (hb.mass i)
  · intro j hj
    simp_rw [affineA,affineD,mix_mul]
    exact (weighted hs (fun i => A c a i j) (fun i => A c b i j) p hp).trans_lt
      (mix_lt hs (ha.col j hj) (hb.col j hj))
  · have he (i : Fin n) : tangent c (mix s a b) v w i =
        mix s (tangent c a v w i) (tangent c b v w i) := by
      simp only [tangent,Pi.add_apply,affineMV,const_add_mix]
    have hc : cap p (tangent c (mix s a b) v w) ≤
        mix s (cap p (tangent c a v w)) (cap p (tangent c b v w)) := by
      unfold cap
      rw [← mix_all]
      apply sum_le_sum
      intro i _
      rw [he]
      by_cases hi : i = 0
      · simp only [if_pos hi,le_refl]
      simp only [if_neg hi,← mix_mul]
      exact mul_le_mul_of_nonneg_right (abs_mix hs _ _) (hp i).le
    have ht := mix_lt hs ha.slope hb.slope
    rw [mix_id,← mix_add,mix_id] at ht
    exact lt_of_le_of_lt (add_le_add hc le_rfl) ht

lemma box_mix (hq : ∀ i, 0 < q i)
    (ha : Encloses c a q v) (hb : Encloses c b q v)
    (hs : s ∈ Set.Icc (0:ℝ) 1) : Encloses c (mix s a b) q v := by
  intro i hi
  simp_rw [affineA,affineMV,affineD,mix_mul]
  have ht := mix_lt hs (ha i hi) (hb i hi)
  rw [← mix_add] at ht
  exact lt_of_le_of_lt (add_le_add (weighted hs (A c a i) (A c b i) q hq)
    (abs_mix hs _ _)) ht

theorem from_endpoints (hn : n ≤ 32) {u : Vec n}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2)
    (hp : ∀ i, 0 < p i) (hp0 : p 0 = 1) (hq : ∀ i, 0 < q i)
    (hv : v 0 = 1) (hu : u 0 = 1) (hw : w 0 = 0)
    (h0 : Global c 0 p q v w) (h2 : Global c 2 p q v w)
    (hlo : Encloses c a q v) (hhi : Encloses c b q v)
    (hl : cap p (-mv (M n c a) v) < 0) (hh : cap p (mv (M n c b) u) < 0) :
    Bracket n c a b := by
  have hg (t : ℝ) (ht : 0 ≤ t) (ht2 : t ≤ 2) : Global c t p q v w := by
    obtain ⟨s,hs,rfl⟩ := blend (by norm_num : (0:ℝ)<2) ht ht2
    exact global_mix hp h0 h2 hs
  refine crossing hn ha hab hb hq hv hu hw (fun x h h' =>
    control hp hp0 (hg x h h').mass (hg x h h').col) ?_ (fun x h h' =>
      (hg x h h').slope) hl hh
  intro x hx hx'
  obtain ⟨s,hs,rfl⟩ := blend hab hx hx'
  exact box_mix hq hlo hhi hs

#print axioms from_endpoints
end
end Gap.Cutoff

