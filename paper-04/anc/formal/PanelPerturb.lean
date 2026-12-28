import PanelCorollary

/- Signed certificates under simultaneous lag and repulsion errors.
   The loss formulas below are expanded sums, so every matrix entry
   may take its own worst sign. -/
namespace Gap.Panel
open Finset Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {m : ℕ} {δ : ℝ}

lemma margin_stable (X Y : Matrix (Fin m) (Fin m) ℝ) (i : Fin m)
    (h : (∑ j, |Y i j - X i j|) < Dominance.margin X i) :
    0 < Dominance.margin Y i := by
  let t := univ.erase i
  have splitRow (v : Fin m → ℝ) : ∑ j, v j = (∑ j ∈ t, v j) + v i :=
    (sum_erase_add _ _ (mem_univ i)).symm
  have hoff : (∑ j ∈ t, |Y i j|) ≤
      (∑ j ∈ t, |X i j|) + (∑ j ∈ t, |Y i j - X i j|) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    calc
      |Y i j| = |X i j + (Y i j - X i j)| := by congr 1; ring
      _ ≤ _ := abs_add _ _
  unfold Dominance.margin at h ⊢
  rw [splitRow (fun j => |Y i j - X i j|),splitRow (fun j => |X i j|)] at h
  have hpos : (∑ j ∈ t, |Y i j|) < Y i i := by
    linarith only [hoff,h,le_abs_self (X i i),neg_abs_le (Y i i-X i i)]
  have hdiag : 0 < Y i i := lt_of_le_of_lt (sum_nonneg fun j _ => abs_nonneg _) hpos
  rw [splitRow (fun j => |Y i j|),abs_of_pos hdiag]
  linarith only [hpos]

def charge (w : Fin m → ℝ) (i j : Fin m) :=
  (if i = j then 2 * (m:ℝ) * w i else 0) + 3 * w i

def impact (w : Fin m → ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :=
  ∑ j, ∑ k, |R k i| * ∑ l, (charge w k l + charge w l k) * |R l j|

def loss (w : Fin m → ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :=
  let u := fun l => ∑ j, |R l j|
  ∑ k, |R k i| * (4*(m:ℝ)*w k*u k + 3*(w k*(∑ j, u j) + ∑ j, w j*u j))

lemma impact_eq_loss (w : Fin m → ℝ) (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) :
    impact w R i = loss w R i := by
  let u := fun l => ∑ j, |R l j|
  unfold impact loss
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum,sum_comm]
  apply congrArg (fun t => |R k i| * t)
  have step (l : Fin m) : (∑ j, (charge w k l + charge w l k) * |R l j|) =
      (if l = k then 4*(m:ℝ)*w k*u k else 0) + 3*w k*u l + 3*(w l*u l) := by
    rw [← mul_sum]
    change (charge w k l + charge w l k) * u l = _
    by_cases h : l = k
    · subst l; simp only [charge,if_pos rfl,if_true]; ring
    · simp only [charge,if_neg h,if_neg (Ne.symm h)]; ring
  simp_rw [step]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  simp only [sum_ite_eq,sum_ite_eq',mem_univ,if_true]
  dsimp only [u]
  ring

lemma weight_bound {A B A' B' : Fin m → Fin m → ℝ} (d w : Fin m → ℝ)
    (hw : ∀ i, 0 < w i) (hA : ∀ i j, |A' i j - A i j| ≤ 3*δ)
    (hB : ∀ i j, |B' i j - B i j| ≤ 2*δ) (i j : Fin m) :
    |Applied.weight d w A' B' i j - Applied.weight d w A B i j| ≤ charge w i j * δ := by
  simp only [Applied.weight,Matrix.of_apply,← mul_sub,abs_mul,abs_of_pos (hw i)]
  by_cases hij : i = j
  · subst j
    have hs : |Gap.diag d B' i - Gap.diag d B i| ≤ (m:ℝ)*(2*δ) := by
      unfold Gap.diag
      rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simpa using (sum_le_sum (s := univ) fun k _ => hB i k)
    simp only [if_pos rfl,if_true]
    rw [sub_sub_sub_comm]
    have h := (abs_sub _ _).trans (add_le_add hs (hA i i))
    refine (mul_le_mul_of_nonneg_left h (hw i).le).trans_eq ?_
    simp only [charge,if_pos rfl,if_true]
    ring
  · simp only [if_neg hij,zero_sub,neg_sub_neg,charge,zero_add]
    rw [abs_sub_comm (A i j)]
    exact (mul_le_mul_of_nonneg_left (hA i j) (hw i).le).trans_eq (by ring)

lemma impact_bound {V W : Matrix (Fin m) (Fin m) ℝ} (w : Fin m → ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (i : Fin m)
    (hv : ∀ k l, |W k l - V k l| ≤ charge w k l * δ) :
    (∑ j, |Applied.congruence R W i j - Applied.congruence R V i j|) ≤
      impact w R i * δ := by
  unfold impact
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  simp only [Applied.congruence,Matrix.mul_apply,Matrix.add_apply,transpose_apply]
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← mul_sub,abs_mul,mul_assoc,← sum_sub_distrib,sum_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun l _ => ?_)) (abs_nonneg _)
  rw [← sub_mul,abs_mul,add_sub_add_comm]
  have h := (abs_add _ _).trans (add_le_add (hv k l) (hv l k))
  exact (mul_le_mul_of_nonneg_right h (abs_nonneg (R l j))).trans_eq (by ring)

variable {c : Case} {p q : ℕ} {rs clips : List ℕ}

lemma balance_bound {B B' : Fin c.dim → Fin c.dim → ℝ}
    (hB : ∀ i j, |B' i j - B i j| ≤ 2*δ) (i : Fin c.dim) :
    balance (c := c) c.freqReal c.dos B i ≤
      balance (c := c) c.freqReal c.dos B' i + (∑ k, (2*c.dos i + 2*c.dos k)) * δ := by
  have hs (k : Fin c.dim) :
      c.dos i * B i k - c.dos k * B k i ≤
        c.dos i * B' i k - c.dos k * B' k i + (2*c.dos i + 2*c.dos k) * δ := by
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp (hB i k)).1 (dos_pos c i).le
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (hB k i)).2 (dos_pos c k).le
    linarith only [h₁,h₂]
  have h := sum_le_sum (s := univ) fun k _ => hs k
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul] at h
  unfold balance Gap.diag
  linarith only [h]

structure LossProducts (c : Case) (rs : List ℕ) (R : Matrix (Fin c.dim) (Fin c.dim) ℝ) : Prop where
  balance_eq (i : Fin c.dim) :
    (Signed.balanceLoss (row rs i):ℝ) = 2 * ((c.dim:ℝ) * c.dos i + ∑ k, c.dos k)
  margin_eq (i : Fin c.dim) :
    (Signed.marginLoss (row rs i):ℝ) = loss c.dos R i

theorem robust_of_products (hc : c ∈ panel) (he : c.cert = .zero p rs q clips)
    (R : Matrix (Fin c.dim) (Fin c.dim) ℝ)
    (hp : SignedProducts c rs R) (hl : LossProducts c rs R)
    {A B : Fin c.dim → Fin c.dim → ℝ}
    (hA : ∀ i j, |A i j - c.aReal i j| ≤ 3*((p:ℝ)/S))
    (hB : ∀ i j, |B i j - c.bReal i j| ≤ 2*((p:ℝ)/S))
    {x y : Fin c.dim → ℝ} (h : solves c.freqReal A B x y) : x = 0 ∧ y = 0 := by
  have hs := Root.S_pos
  have hr := (signed_rows (checked c hc) he).2.2.1
  refine Applied.signed_panel R (freq_pos c) ?_ (dos_pos c) ?_ ?_ h
  · intro i j
    have hm := normal_margin (checked c hc) i j
    rw [he,Cert.units] at hm
    have hh : (2:ℝ) * (max p q : ℕ) ≤ (c.B i j : ℝ) := by exact_mod_cast hm
    have ht : (p:ℝ) ≤ (max p q : ℕ) := by exact_mod_cast le_max_left p q
    have hb : 2*((p:ℝ)/S) ≤ c.bReal i j := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    linarith only [hb,(abs_le.mp (hB i j)).1]
  · intro i
    have hi : (Signed.column (row rs i):ℝ) + (p:ℝ) * Signed.balanceLoss (row rs i) ≤
        (Signed.weightedDiag (row rs i):ℝ) := by exact_mod_cast (hr i).1
    have hb := balance_bound (c := c) hB i
    have he' : (∑ k, (2*c.dos i + 2*c.dos k)) = (Signed.balanceLoss (row rs i):ℝ) := by
      rw [hl.balance_eq i,sum_add_distrib,sum_const,← mul_sum]
      simp only [card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    rw [he'] at hb
    have hb' := mul_le_mul_of_nonneg_left hb hs.le
    rw [hp.balance_eq i,mul_add,mul_comm (Signed.balanceLoss (row rs i):ℝ) ((p:ℝ)/S),
      ← mul_assoc,mul_div_cancel₀ _ hs.ne'] at hb'
    have hz : 0 ≤ (S:ℝ)*balance (c := c) c.freqReal c.dos B i := by linarith only [hi,hb']
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hz hs)
  · intro i
    apply margin_stable (Applied.congruence R (Applied.weight c.freqReal c.dos c.aReal c.bReal))
    refine lt_of_le_of_lt (impact_bound c.dos R i
      (weight_bound c.freqReal c.dos (dos_pos c) hA hB)) ?_
    have hi : (Signed.absSum (row rs i):ℝ) + (p:ℝ) * Signed.marginLoss (row rs i) <
        (Signed.twiceDiag (row rs i):ℝ) := by exact_mod_cast (hr i).2
    change impact c.dos R i * ((p:ℝ)/S) < rowMargin c R c.aReal c.bReal i
    rw [impact_eq_loss,← hl.margin_eq,← mul_div_assoc,div_lt_iff hs,mul_comm (rowMargin _ _ _ _ _),
      hp.margin_eq]
    linarith only [hi]

lemma packed_error {a b d a' b' d' : ℝ}
    (ha : |a'-a| ≤ δ) (hb : |b'-b| ≤ δ) (hd : |d'-d| ≤ δ) :
    |(a'+b'-d')-(a+b-d)| ≤ 3*δ ∧ |(a'-b')-(a-b)| ≤ 2*δ := by
  rw [abs_le] at ha hb hd
  constructor <;> rw [abs_le] <;> constructor <;> linarith

#print axioms margin_stable
#print axioms impact_eq_loss
#print axioms impact_bound
#print axioms robust_of_products
#print axioms packed_error
end
end Gap.Panel
