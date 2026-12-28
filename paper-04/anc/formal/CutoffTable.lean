import CutoffSchur

/- Integer version of the endpoint tests. The matrix scale is 10^7 S
   and every trial vector is specified in units of 10^(-13). -/
namespace Gap.Cutoff
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {n : ℕ} [NeZero n] {a b c t : ℕ}
abbrev IntVec (n : ℕ) := Fin n → ℤ
abbrev IntMat (n : ℕ) := Fin n → Fin n → ℤ

def zsum (f : IntVec n) : ℤ :=
  Onset.sumTo (fun i => if h : i < n then f ⟨i,h⟩ else 0) n

def F : ℤ := 10000000000000
def T : ℝ := 10000000 * (S : ℝ)
def L : ℝ := (F : ℝ)
def val (v : IntVec n) (i : Fin n) := (v i : ℝ) / L
def atPoint (t : ℕ) : ℝ := t / 10000000
def zM (c t : ℕ) (i j : Fin n) : ℤ := 10000000 * base c i j + (t : ℤ) * slope n i j
def zA (c t : ℕ) (i j : Fin n) : ℤ :=
  (t : ℤ) * (near i j + far i j) - if j.val < c then 4000000 * (S : ℤ) else 0
def zD (c t : ℕ) (i : Fin n) : ℤ := zM c t i i + zA c t i i
def zG (i j : Fin n) : ℤ := 10000000 * slope n i j

def act (m : IntMat n) (v : IntVec n) (i : Fin n) : ℤ := zsum fun j => m i j * v j
def budget (f v : IntVec n) : ℤ := zsum fun j => |f j| * v j
def zcap (p v : IntVec n) : ℤ :=
  zsum fun i => if i = 0 then v i * F else |v i| * p i
def zerr (p q : IntVec n) : ℤ := zsum fun i => budget (zG i) q * p i

structure Witness (n : ℕ) where
  p : IntVec n
  q : IntVec n
  v : IntVec n
  u : IntVec n
  w : IntVec n

def gradients (c t : ℕ) (z : Witness n) (i : Fin n) : ℤ :=
  act zG z.v i + act (zM c t) z.w i

def testGlobal (c t : ℕ) (z : Witness n) : Prop :=
  (∀ i : Fin n, 0 < zD c t i) ∧
  (∀ j, j ≠ 0 → budget (fun i => zA c t i j) z.p < zD c t j * z.p j) ∧
  zcap z.p (gradients c t z) + zerr z.p z.q < 0

def testBox (c t : ℕ) (z : Witness n) : Prop :=
  ∀ i, i ≠ 0 → budget (zA c t i) z.q + |act (zM c t) z.v i| < zD c t i * z.q i

instance (c t : ℕ) (z : Witness n) : Decidable (testGlobal c t z) :=
  by unfold testGlobal; infer_instance
instance (c t : ℕ) (z : Witness n) : Decidable (testBox c t z) :=
  by unfold testBox; infer_instance

def verify (c a b : ℕ) (z : Witness n) : Prop :=
  (∀ i, 0 < z.p i ∧ 0 < z.q i) ∧ z.p 0 = F ∧ z.v 0 = F ∧ z.u 0 = F ∧ z.w 0 = 0 ∧
  testGlobal c 0 z ∧ testGlobal c 20000000 z ∧ testBox c a z ∧ testBox c b z ∧
  zcap z.p (-act (zM c a) z.v) < 0 ∧ zcap z.p (act (zM c b) z.u) < 0

instance (c a b : ℕ) (z : Witness n) : Decidable (verify c a b z) :=
  by unfold verify; infer_instance

lemma tpos : 0 < T := by norm_num [T,S]
lemma lpos : 0 < L := by norm_num [L,F]

lemma cast_sum (v : IntVec n) : (zsum v : ℝ) = ∑ i, (v i : ℝ) := by
  rw [zsum,Onset.sumTo_eq,← Fin.sum_univ_eq_sum_range,Int.cast_sum]
  simp

lemma cast_val (v : IntVec n) (i : Fin n) : (v i : ℝ) = L * val v i :=
  by rw [val, mul_comm, div_mul_cancel₀ _ lpos.ne']

lemma cast_M (hn : n ≤ 32) (c t : ℕ) (i j : Fin n) :
    (zM c t i j : ℝ) = T * M n c (atPoint t) i j := by
  have h : (S : ℝ) * M n c (atPoint t) i j =
      (base c i j : ℝ) + atPoint t * slope n i j :=
    congrArg (fun m : Mat n => m i j) (scale_pencil hn c _)
  rw [T, mul_assoc, h]
  unfold zM atPoint
  push_cast
  ring

lemma cast_A (hn : n ≤ 32) (c t : ℕ) (i j : Fin n) :
    (zA c t i j : ℝ) = T * A c (atPoint t) i j := by
  unfold A zA T
  push_cast
  rw [mul_assoc _ (S : ℝ),mul_sub (S : ℝ),mul_add (S : ℝ),scale_near hn,scale_far hn]
  unfold atPoint
  split_ifs <;> push_cast <;> ring

lemma cast_D (hn : n ≤ 32) (c t : ℕ) (i : Fin n) :
    (zD c t i : ℝ) = T * diag d (B (atPoint t)) i := by
  rw [zD,Int.cast_add,cast_M hn,cast_A hn,← mul_add]
  simp [M,diag]

lemma cast_G (i j : Fin n) : (zG i j : ℝ) = T * grad n i j := by
  have hs : (S : ℝ) ≠ 0 := by norm_num [S]
  simp only [zG,T,grad,Matrix.of_apply,Int.cast_mul,Int.cast_ofNat]
  field_simp <;> ring

lemma cast_act (m : IntMat n) (r : Mat n) (v : IntVec n)
    (h : ∀ i j, (m i j : ℝ) = T * r i j) (i : Fin n) :
    (act m v i : ℝ) = T * L * mv r (val v) i := by
  rw [act,cast_sum,mv,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Int.cast_mul,h,cast_val]
  ring

lemma cast_budget (f v : IntVec n) (r : Vec n)
    (h : ∀ i, (f i : ℝ) = T * r i) :
    (budget f v : ℝ) = T * L * ∑ i, |r i| * val v i := by
  rw [budget,cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul,Int.cast_abs,h,abs_mul,abs_of_pos tpos,cast_val]
  ring

lemma cast_cap (p v : IntVec n) (r : Vec n)
    (h : ∀ i, (v i : ℝ) = T * L * r i) :
    (zcap p v : ℝ) = T * L * L * cap (val p) r := by
  rw [zcap,cast_sum,cap,mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i = 0
  · rw [if_pos hi,if_pos hi,Int.cast_mul,h,show (F:ℝ) = L from rfl]
    ring
  rw [if_neg hi,if_neg hi,Int.cast_mul,Int.cast_abs,h,abs_mul,
    abs_of_pos (mul_pos tpos lpos),cast_val]
  ring

lemma cast_err (p q : IntVec n) :
    (zerr p q : ℝ) = T * L * L * err (val p) (val q) := by
  rw [zerr,cast_sum,err,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul,cast_budget _ q _ (cast_G i),cast_val]
  ring

lemma cast_gradients (hn : n ≤ 32) (c t : ℕ) (z : Witness n) (i : Fin n) :
    (gradients c t z i : ℝ) = T * L * tangent c (atPoint t) (val z.v) (val z.w) i := by
  rw [gradients,Int.cast_add,cast_act _ _ _ cast_G,cast_act _ _ _ (cast_M hn c t),
    tangent, Pi.add_apply,mul_add]

lemma global_ok (hn : n ≤ 32) {z : Witness n} (h : testGlobal c t z) :
    Global c (atPoint t) (val z.p) (val z.q) (val z.v) (val z.w) := by
  obtain ⟨hd,hp,hg⟩ := h
  constructor
  · intro i
    have he := Int.cast_pos (R := ℝ) |>.mpr (hd i)
    rw [cast_D hn] at he
    exact pos_of_mul_pos_right he tpos.le
  · intro j hj
    have he := (Int.cast_lt (R := ℝ)).mpr (hp j hj)
    rw [cast_budget _ _ (fun i => A c (atPoint t) i j) (fun i => cast_A hn c t i j),
      Int.cast_mul,cast_D hn,cast_val z.p] at he
    apply (mul_lt_mul_iff_of_pos_left (mul_pos tpos lpos)).mp
    linarith only [he]
  · have he := (Int.cast_lt (R := ℝ)).mpr hg
    rw [Int.cast_add,cast_cap _ _ _ (cast_gradients hn c t z),cast_err,Int.cast_zero,
      ← mul_add] at he
    exact neg_of_mul_neg_right he (mul_pos (mul_pos tpos lpos) lpos).le

lemma box_ok (hn : n ≤ 32) {z : Witness n} (h : testBox c t z) :
    Encloses c (atPoint t) (val z.q) (val z.v) := by
  intro i hi
  have he := (Int.cast_lt (R := ℝ)).mpr (h i hi)
  rw [Int.cast_add,cast_budget _ _ _ (cast_A hn c t i),Int.cast_abs,
    cast_act _ _ _ (cast_M hn c t),abs_mul,abs_of_pos (mul_pos tpos lpos),
    Int.cast_mul,cast_D hn,cast_val z.q] at he
  apply (mul_lt_mul_iff_of_pos_left (mul_pos tpos lpos)).mp
  linarith only [he]

theorem certified (hn : n ≤ 32) {z : Witness n} (ha : 0 < a) (hab : a < b) (hb : b ≤ 20000000)
    (h : verify c a b z) : Bracket n c (atPoint a) (atPoint b) := by
  obtain ⟨hp,hp0,hv,hu,hw,h0,h2,hl,hh,hs,ht⟩ := h
  have hr := global_ok hn h0
  have hr' := global_ok hn h2
  rw [show atPoint 0 = 0 by norm_num [atPoint]] at hr
  rw [show atPoint 20000000 = 2 by norm_num [atPoint]] at hr'
  have hba : atPoint a < atPoint b :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num)
  have hbb : atPoint b ≤ 2 := by
    have he : (b : ℝ) ≤ 20000000 := by exact_mod_cast hb
    unfold atPoint
    linarith
  have hu1 (f : IntVec n) (hf : f 0 = F) : val f 0 = 1 := by
    rw [val,hf]; exact div_self lpos.ne'
  refine from_endpoints hn (by unfold atPoint; positivity) hba hbb
    (fun i => div_pos (Int.cast_pos.mpr (hp i).1) lpos) (hu1 z.p hp0)
    (fun i => div_pos (Int.cast_pos.mpr (hp i).2) lpos)
    (hu1 z.v hv) (hu1 z.u hu) (by simp [val,hw]) hr hr' (box_ok hn hl) (box_ok hn hh) ?_ ?_
  · have he := (Int.cast_lt (R := ℝ)).mpr hs
    have hm (i : Fin n) : ((-act (zM c a) z.v) i : ℤ) = -(act (zM c a) z.v i) := rfl
    have hcast (i : Fin n) : (((-act (zM c a) z.v) i : ℤ) : ℝ) =
        T * L * (-mv (M n c (atPoint a)) (val z.v)) i := by
      rw [hm,Int.cast_neg,cast_act _ _ _ (cast_M hn c a),Pi.neg_apply,mul_neg]
    rw [cast_cap _ _ _ hcast,Int.cast_zero] at he
    exact neg_of_mul_neg_right he (mul_pos (mul_pos tpos lpos) lpos).le
  · have he := (Int.cast_lt (R := ℝ)).mpr ht
    rw [cast_cap _ _ _ (cast_act _ _ z.u (cast_M hn c b)),Int.cast_zero] at he
    exact neg_of_mul_neg_right he (mul_pos (mul_pos tpos lpos) lpos).le

#print axioms global_ok
#print axioms box_ok
#print axioms certified
end
end Gap.Cutoff


/- Witnesses for the six additional rows. Each finite check evaluates in
   the kernel. The table-producing script is not part of the proof. -/
namespace Gap.Cutoff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

/- Supply only Eq.refl true as the proof of each closed Boolean equality.
   The kernel must reduce the full integer calculation to accept it. -/
elab "cutoff_refl" : tactic => do
  (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.toExpr true))

private def grid4C2 : Witness 4 where
  p := fun i => [10000000000000, 6878400000000, 4760990000000, 3042810000000].getD i.val 0
  q := fun i => [10000000, 1000000000, 1000000000, 1000000000].getD i.val 0
  v := fun i => [10000000000000, 2661822446693, 1029723683871, 365901935381].getD i.val 0
  u := fun i => [10000000000000, 2661822830517, 1029723898964, 365902063862].getD i.val 0
  w := fun i => [0, 3825715186260, 2131593643039, 1266724960326].getD i.val 0

private theorem checked4C2 : decide (verify 2 10405374 10405375 grid4C2) = true := by
  cutoff_refl

theorem bracket4C2 : Bracket 4 2 (10405374/10000000) (10405375/10000000) := by
  have hh := certified (n := 4) (c := 2) (a := 10405374) (b := 10405375) (z := grid4C2)
    (by decide) (by decide) (by decide) (by decide) (of_decide_eq_true checked4C2)
  simpa only [atPoint, Nat.cast_ofNat] using hh

#print axioms bracket4C2

private def grid8C6 : Witness 8 where
  p := fun i => [10000000000000, 4871870000000, 2345390000000, 1234170000000, 940600000000, 769580000000, 578180000000, 423050000000].getD i.val 0
  q := fun i => [10000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000].getD i.val 0
  v := fun i => [10000000000000, 2641277391105, 1002007430348, 344068918810, 44528856927, -98082366591, -166083780352, -196880727577].getD i.val 0
  u := fun i => [10000000000000, 2641277661310, 1002007578024, 344069004978, 44528907628, -98082337112, -166083763874, -196880719297].getD i.val 0
  w := fun i => [0, 2725606199626, 1454158805996, 829164116962, 476643573560, 269749981248, 145177128447, 67983025420].getD i.val 0

private theorem checked8C6 : decide (verify 6 12033300 12033301 grid8C6) = true := by
  cutoff_refl

theorem bracket8C6 : Bracket 8 6 (12033300/10000000) (12033301/10000000) := by
  have hh := certified (n := 8) (c := 6) (a := 12033300) (b := 12033301) (z := grid8C6)
    (by decide) (by decide) (by decide) (by decide) (of_decide_eq_true checked8C6)
  simpa only [atPoint, Nat.cast_ofNat] using hh

#print axioms bracket8C6

private def grid16C2 : Witness 16 where
  p := fun i => [10000000000000, 5139230000000, 3383770000000, 2068110000000, 1339620000000, 902640000000, 628010000000, 449250000000, 329400000000, 246960000000, 188920000000, 147200000000, 116640000000, 93860000000, 76560000000, 63070000000].getD i.val 0
  q := fun i => [10000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000].getD i.val 0
  v := fun i => [10000000000000, 2658647183613, 1029383677467, 376149315331, 78029038052, -64863661827, -133869514008, -165853104430, -178688503552, -181465977719, -178974703893, -173803800692, -167376798197, -160479686686, -153531562693, -146704892131].getD i.val 0
  u := fun i => [10000000000000, 2658647469426, 1029383836584, 376149411155, 78029097310, -64863624600, -133869490403, -165853089437, -178688494114, -181465971932, -178974700545, -173803798996, -167376797635, -160479686910, -153531563465, -146704893284].getD i.val 0
  w := fun i => [0, 2883810775548, 1570225967432, 927004926793, 563077645293, 347710973692, 216564674547, 134744658735, 82576905674, 48662297466, 26235008643, 11187054400, 969827501, -6029554046, -10845910092, -14131021712].getD i.val 0

private theorem checked16C2 : decide (verify 2 12036844 12036845 grid16C2) = true := by
  cutoff_refl

theorem bracket16C2 : Bracket 16 2 (12036844/10000000) (12036845/10000000) := by
  have hh := certified (n := 16) (c := 2) (a := 12036844) (b := 12036845) (z := grid16C2)
    (by decide) (by decide) (by decide) (by decide) (of_decide_eq_true checked16C2)
  simpa only [atPoint, Nat.cast_ofNat] using hh

#print axioms bracket16C2

private def grid16C6 : Witness 16 where
  p := fun i => [10000000000000, 4667250000000, 2230870000000, 1251630000000, 973490000000, 796500000000, 526240000000, 379100000000, 279370000000, 210260000000, 161340000000, 126020000000, 100060000000, 80650000000, 65880000000, 54340000000].getD i.val 0
  q := fun i => [10000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000].getD i.val 0
  v := fun i => [10000000000000, 2642114464609, 1003467207859, 345885515411, 46602606796, -95725079073, -163331065167, -193579239444, -204607691182, -205638190980, -201519304973, -194861426516, -187089862705, -178982551664, -170944252726, -163123893386].getD i.val 0
  u := fun i => [10000000000000, 2642114712788, 1003467343253, 345885594202, 46602652973, -95725052378, -163331050342, -193579231966, -204607688307, -205638191015, -201519306855, -194861429568, -187089866490, -178982555896, -170944257218, -163123898006].getD i.val 0
  w := fun i => [0, 2528983779127, 1341864516215, 760670332002, 434332798268, 243751482753, 129892634448, 60675622226, 18032849458, -8466729682, -24978576224, -35210399011, -41438891005, -45085445861, -47041891903, -47836576352].getD i.val 0

private theorem checked16C6 : decide (verify 6 12542634 12542635 grid16C6) = true := by
  cutoff_refl

theorem bracket16C6 : Bracket 16 6 (12542634/10000000) (12542635/10000000) := by
  have hh := certified (n := 16) (c := 6) (a := 12542634) (b := 12542635) (z := grid16C6)
    (by decide) (by decide) (by decide) (by decide) (of_decide_eq_true checked16C6)
  simpa only [atPoint, Nat.cast_ofNat] using hh

#print axioms bracket16C6

private def grid32C2 : Witness 32 where
  p := fun i => [10000000000000, 5064590000000, 3310390000000, 2015140000000, 1300620000000, 873510000000, 605900000000, 432140000000, 315900000000, 236080000000, 179960000000, 139670000000, 110160000000, 88170000000, 71510000000, 58710000000, 48720000000, 40840000000, 34550000000, 29470000000, 25330000000, 21930000000, 19100000000, 16740000000, 14750000000, 13070000000, 11630000000, 10400000000, 9340000000, 8420000000, 7620000000, 6920000000].getD i.val 0
  q := fun i => [10000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000].getD i.val 0
  v := fun i => [10000000000000, 2659486425915, 1030714628845, 377721742049, 79690396459, -63191863751, -132222336851, -164241895750, -177111877160, -179915570713, -177438056054, -172265802165, -165820942495, -158891572032, -151912807489, -145119960040, -138633994269, -132510148973, -126766039613, -121398096663, -116391256086, -111724688328, -107375174190, -103319071022, -99533430410, -95996604323, -92688540664, -89590875267, -86686823371, -83960620934, -81395397843, -78966696560].getD i.val 0
  u := fun i => [10000000000000, 2659486705117, 1030714784285, 377721835680, 79690454389, -63191827327, -132222313724, -164241881027, -177111867859, -179915564973, -177438052693, -172265800415, -165820941848, -158891572148, -151912808135, -145119961055, -138633995540, -132510150420, -126766041179, -121398098307, -116391257778, -111724690046, -107375175918, -103319072749, -99533432126, -95996606023, -92688542344, -89590876924, -86686825002, -83960622539, -81395399421, -78966698109].getD i.val 0
  w := fun i => [0, 2824741310768, 1536624523033, 906643639815, 550622296275, 340131718574, 212051447101, 132194747416, 81308140749, 48246746600, 26401119883, 11761322903, 1841366658, -4931868943, -9573268645, -12749540984, -14906118903, -16345288366, -17275169016, -17840956131, -18145177752, -18261035398, -18241320631, -18124459097, -17938662996, -17704820684, -17438529136, -17151523198, -16852617963, -16548028542, -16240134168, -15922099592].getD i.val 0

private theorem checked32C2 : decide (verify 2 12170739 12170740 grid32C2) = true := by
  cutoff_refl

theorem bracket32C2 : Bracket 32 2 (12170739/10000000) (12170740/10000000) := by
  have hh := certified (n := 32) (c := 2) (a := 12170739) (b := 12170740) (z := grid32C2)
    (by decide) (by decide) (by decide) (by decide) (of_decide_eq_true checked32C2)
  simpa only [atPoint, Nat.cast_ofNat] using hh

#print axioms bracket32C2

private def grid32C6 : Witness 32 where
  p := fun i => [10000000000000, 4624230000000, 2209420000000, 1261970000000, 981530000000, 803080000000, 516130000000, 370320000000, 271820000000, 203780000000, 155740000000, 121120000000, 95700000000, 76700000000, 62290000000, 51190000000, 42520000000, 35670000000, 30190000000, 25770000000, 22160000000, 19190000000, 16730000000, 14660000000, 12930000000, 11450000000, 10200000000, 9120000000, 8190000000, 7390000000, 6690000000, 6070000000].getD i.val 0
  q := fun i => [10000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000].getD i.val 0
  v := fun i => [10000000000000, 2642995034707, 1004870231105, 347551409158, 48371286290, -93937000465, -161561384403, -191840520601, -202898728902, -203950075279, -199838478481, -193171246909, -185372032056, -177221235964, -169142446959, -161358396749, -153977797884, -147044589119, -140566265694, -134530343644, -128913979902, -123689590930, -118828107569, -114300824210, -110080410023, -106141421554, -102460517134, -99016476576, -95790016718, -92763107048, -89916492222, -87222199924].getD i.val 0
  u := fun i => [10000000000000, 2642995277123, 1004870363387, 347551486186, 48371331486, -93936974280, -161561369801, -191840513167, -202898725959, -203950075174, -199838480177, -193171249743, -185372035601, -177221239940, -169142451182, -161358401096, -153977802274, -147044593497, -140566270024, -134530347903, -128913984075, -123689595008, -118828111549, -114300828088, -110080413800, -106141425231, -102460520714, -99016480062, -95790020113, -92763110355, -89916495445, -87222203065].getD i.val 0
  w := fun i => [0, 2478406781675, 1314055893754, 744718083885, 425404206095, 239094471150, 127869214620, 60296107253, 18692771315, -7139660461, -23214500428, -33150872947, -39169536596, -42658081634, -44498137427, -45258462232, -45311011544, -44901954721, -44195866647, -43303670899, -42300577846, -41237765041, -40150085476, -39061219302, -37987158728, -36938592236, -35922549356, -34943524609, -34004156070, -33105231196, -32243781648, -31405943458].getD i.val 0

private theorem checked32C6 : decide (verify 6 12688128 12688129 grid32C6) = true := by
  cutoff_refl

theorem bracket32C6 : Bracket 32 6 (12688128/10000000) (12688129/10000000) := by
  have hh := certified (n := 32) (c := 6) (a := 12688128) (b := 12688129) (z := grid32C6)
    (by decide) (by decide) (by decide) (by decide) (of_decide_eq_true checked32C6)
  simpa only [atPoint, Nat.cast_ofNat] using hh

#print axioms bracket32C6
end Gap.Cutoff

