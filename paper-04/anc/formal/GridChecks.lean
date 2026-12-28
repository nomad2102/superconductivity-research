import GridData
import FiniteOnset

namespace Gap.Grid
open Finset Cutoff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {n : ℕ} [NeZero n]

structure Low (n : ℕ) where
  p : Z n
  r : Z n
  u : Z n
  v : Z n
  w : Z n
  u' : Z n
  v' : Z n
  w' : Z n
  g : ℤ

structure High (n : ℕ) where
  p : Z n
  r : Z n
  u : Z n
  v : Z n

def vecOK (p r : Z n) : Prop := p 0 = L ∧ r 0 = L ∧ (∀ i, 0 < p i ∧ 0 < r i)
instance (p r : Z n) : Decidable (vecOK p r) := by unfold vecOK; infer_instance

def lowVec (s : Low n) : Prop :=
  vecOK s.p s.r ∧ BoxOK s.u s.v s.w ∧ BoxOK s.u' s.v' s.w'
instance (s : Low n) : Decidable (lowVec s) := by unfold lowVec; infer_instance

def highVec (s : High n) : Prop :=
  vecOK s.p s.r ∧ s.v 0 = 0 ∧ ∀ i, 0 ≤ s.v i ∧ (s.v i)^2 * (L^2 + (s.u i)^2) ≤ L^4
instance (s : High n) : Decidable (highVec s) := by unfold highVec; infer_instance

def cost (s : Low n) (t : ℕ) (j : I n) := total (fun i => s.p i * s.r i * b t i j)
def extra (s : Low n) (t : ℕ) (j : I n) :=
  if j = 0 then 0 else (s.p j * mass t j * s.r j + cost s t j) * (s.r j)^2

def lowTest (s : Low n) (c t : ℕ) : Prop :=
  Shared c t s.p s.u ∧
  (∀ i, L * total (fun j => |a c t i j| * s.w j) ≤ budget t s.v i * s.u' i) ∧
  L * total (fun j => |a c t 0 j| * s.w' j) ≤ budget t s.v' 0 * s.g ∧
  (∀ i, i ≠ 0 → L * total (fun j => |a c t i j| * s.r j) < budget t s.v' i * s.r i) ∧
  L^4 * cost s t 0 + (L^2 + s.g^2) * total (extra s t) < L^6 * mass t (0 : I n)
instance (s : Low n) (c t : ℕ) : Decidable (lowTest s c t) := by unfold lowTest; infer_instance

def highTest (s : High n) (c t : ℕ) : Prop :=
  Shared c t s.p s.u ∧
  (∀ i, i ≠ 0 → (10*L) * total (fun j => max |a c t i j| (b t i j) * s.r j)
     ≤ 9 * budget t s.v i * s.r i)
instance (s : High n) (c t : ℕ) : Decidable (highTest s c t) := by unfold highTest; infer_instance

def costR (s : Low n) (l : ℝ) := pivotCost (val s.p) (val s.r) (B l)
def extraR (s : Low n) (l : ℝ) (j : I n) :=
  (val s.p j * D l j * val s.r j + costR s l j) * (val s.r j)^2
def g (s : Low n) : ℝ := (s.g : ℝ) / 1000000
def margin (s : Low n) (l : ℝ) :=
  D l (0 : I n) - costR s l 0 - (1+g s ^ 2) * ∑ j ∈ univ.erase 0, extraR s l j

structure Early (s : Low n) (c : ℕ) (l : ℝ) extends Bounds c l s.p s.u : Prop where
  again : ∀ i, (∑ j, |A c l i j| * val s.w j) ≤ E l s.v i * val s.u' i
  tight : (∑ j, |A c l 0 j| * val s.w' j) ≤ E l s.v' 0 * g s
  row : ∀ i, i ≠ 0 → (∑ j, |A c l i j| * val s.r j) < E l s.v' i * val s.r i
  good : 0 < margin s l

structure Late (s : High n) (c : ℕ) (l : ℝ) extends Bounds c l s.p s.u : Prop where
  row : ∀ i, i ≠ 0 → (∑ j, max |A c l i j| (B l i j) * val s.r j) ≤
    (9/10) * E l s.v i * val s.r i

lemma cast_cost (hn : n ≤ 32) (s : Low n) (t : ℕ) (j : I n) :
    (cost s t j : ℝ) = (common : ℝ) * 1000000^2 * costR s (point t) j := by
  unfold cost costR pivotCost
  rw [cast_total,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Int.cast_mul,Int.cast_mul,cast_b hn]
  unfold val
  ring

lemma cast_extra (hn : n ≤ 32) (s : Low n) (t : ℕ) :
    (total (extra s t) : ℝ) = (common : ℝ) * 1000000^4 *
      ∑ j ∈ univ.erase 0, extraR s (point t) j := by
  rw [cast_total,← add_sum_erase univ _ (mem_univ (0 : I n))]
  simp only [extra,if_true,Int.cast_zero,zero_add,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [if_neg (mem_erase.mp hj).1,Int.cast_mul,Int.cast_add,Int.cast_mul,
    Int.cast_mul,Int.cast_pow,cast_cost hn,cast_mass hn]
  unfold extraR val
  ring

theorem early (hn : n ≤ 32) {s : Low n} {c t : ℕ} (check : lowTest s c t) :
    Early s c (point t) := by
  obtain ⟨hb,hu,hg,hr,hm⟩ := check
  refine ⟨shared_cast hn hb,?_,?_,?_,?_⟩
  · intro i
    have h := (Int.cast_le (R := ℝ)).mpr (hu i)
    rw [Int.cast_mul,weighted_cast _ _ _ (abs_cast hn c t i),Int.cast_mul,cast_budget hn] at h
    norm_num only [L,Int.cast_ofNat] at h
    apply (mul_le_mul_iff_of_pos_left common_pos).mp
    change _ ≤ (common : ℝ) * (_ * ((s.u' i : ℝ)/1000000))
    linarith only [h]
  · have h := (Int.cast_le (R := ℝ)).mpr hg
    rw [Int.cast_mul,weighted_cast _ _ _ (abs_cast hn c t 0),Int.cast_mul,cast_budget hn] at h
    norm_num only [L,Int.cast_ofNat] at h
    apply (mul_le_mul_iff_of_pos_left common_pos).mp
    unfold g
    linarith only [h]
  · intro i hi
    have h := (Int.cast_lt (R := ℝ)).mpr (hr i hi)
    rw [Int.cast_mul,weighted_cast _ _ _ (abs_cast hn c t i),Int.cast_mul,cast_budget hn] at h
    norm_num only [L,Int.cast_ofNat] at h
    apply (mul_lt_mul_iff_of_pos_left common_pos).mp
    change _ < (common : ℝ) * (_ * ((s.r i : ℝ)/1000000))
    linarith only [h]
  · have h := (Int.cast_lt (R := ℝ)).mpr hm
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,cast_cost hn,
      cast_extra hn,cast_mass hn] at h
    norm_num only [L,Int.cast_ofNat,Int.cast_add,Int.cast_pow] at h
    apply (mul_lt_mul_iff_of_pos_left common_pos).mp
    unfold margin g
    linarith only [h]

lemma cast_max (hn : n ≤ 32) (c t : ℕ) (r : Z n) (i : I n) :
    ((total fun j => max |a c t i j| (b t i j) * r j : ℤ) : ℝ) =
      (common : ℝ) * 1000000 * ∑ j, max |A c (point t) i j| (B (point t) i j) * val r j := by
  rw [cast_total,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Int.cast_mul,Int.cast_max,abs_cast hn,cast_b hn,
    ← mul_max_of_nonneg _ _ common_pos.le]
  unfold val
  ring

theorem late (hn : n ≤ 32) {s : High n} {c t : ℕ} (check : highTest s c t) :
    Late s c (point t) := by
  refine ⟨shared_cast hn check.1,?_⟩
  intro i hi
  have h := (Int.cast_le (R := ℝ)).mpr (check.2 i hi)
  rw [Int.cast_mul,cast_max hn,Int.cast_mul,Int.cast_mul,Int.cast_mul,cast_budget hn] at h
  norm_num only [L,Int.cast_ofNat,Int.cast_mul] at h
  apply (mul_le_mul_iff_of_pos_left common_pos).mp
  change _ ≤ (common : ℝ) * (_ * ((s.r i : ℝ)/1000000))
  linarith only [h]

#print axioms early
#print axioms late
end
end Gap.Grid

/- Convex interpolation of all the inequalities used in both certificates. -/
namespace Gap.Grid
open Finset Cutoff
open Window (mix mix_lt mix_le mix_add mix_id mix_mul mul_mix mix_sub const_add_mix)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {n : ℕ} [NeZero n] {s : ℝ}

omit [NeZero n] in
lemma mix_sum (S : Finset (I n)) (a b : I n → ℝ) :
    ∑ j ∈ S, mix s (a j) (b j) = mix s (∑ j ∈ S, a j) (∑ j ∈ S, b j) := by
  unfold mix
  rw [sum_add_distrib,← mul_sum,← mul_sum]

lemma sum_bound (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b v : I n → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ j, |mix s (a j) (b j)| * v j) ≤
      mix s (∑ j, |a j| * v j) (∑ j, |b j| * v j) := by
  rw [← mix_sum]
  apply sum_le_sum
  intro j _
  rw [← mix_mul]
  apply mul_le_mul_of_nonneg_right _ (hv j)
  unfold mix
  refine (abs_add _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]

omit [NeZero n] in
lemma lineA (c : ℕ) (s a b : ℝ) (i j : I n) :
    A c (mix s a b) i j = mix s (A c a i j) (A c b i j) := by
  unfold A eisLag mix
  ring

omit [NeZero n] in
lemma lineB (s a b : ℝ) (i j : I n) :
    B (mix s a b) i j = mix s (B a i j) (B b i j) := by
  unfold B eisLag mix
  ring

lemma lineD (s a b : ℝ) (i : I n) :
    D (mix s a b) i = mix s (D a i) (D b i) := by
  unfold D diag
  simp_rw [lineB,mix_sum,const_add_mix]

lemma lineE (s a b : ℝ) (v : Z n) (i : I n) :
    E (mix s a b) v i = mix s (E a v i) (E b v i) := by
  unfold E applyRow
  simp_rw [lineB,mix_mul,mix_sum,const_add_mix]

lemma lineC (w : Low n) (s a b : ℝ) (j : I n) :
    costR w (mix s a b) j = mix s (costR w a j) (costR w b j) := by
  unfold costR pivotCost
  simp_rw [lineB,mul_mix,mix_sum]

lemma lineMargin (w : Low n) (s a b : ℝ) :
    margin w (mix s a b) = mix s (margin w a) (margin w b) := by
  unfold margin extraR
  simp_rw [lineD,lineC,mul_mix,mix_mul,mix_add,mix_mul,mix_sum,mul_mix,mix_sub]

lemma vectors {p r : Z n} (hw : vecOK p r) :
    val p 0 = 1 ∧ val r 0 = 1 ∧ (∀ i, 0 < val p i) ∧ (∀ i, 0 < val r i) := by
  exact ⟨by norm_num [val,hw.1,L],by norm_num [val,hw.2.1,L],
    fun i => div_pos (Int.cast_pos.mpr (hw.2.2 i).1) (by norm_num),
    fun i => div_pos (Int.cast_pos.mpr (hw.2.2 i).2) (by norm_num)⟩

lemma mixBounds {a b : ℝ} {p u : Z n} {c : ℕ}
    (ha : Bounds c a p u) (hb : Bounds c b p u)
    (hp : ∀ i, 0 < val p i) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Bounds c (mix s a b) p u := by
  constructor
  · intro i j
    rw [lineB,← mix_id s 0]
    exact mix_le hs (ha.normal i j) (hb.normal i j)
  · intro i
    simp_rw [lineA]
    have h := sum_bound hs (A c a i) (A c b i) (fun _ => 1) (fun _ => zero_le_one)
    simp only [mul_one] at h
    exact h.trans ((mix_le hs (ha.rough i) (hb.rough i)).trans_eq (mix_id _ _))
  · intro j hj
    simp_rw [lineA,lineD,mix_mul]
    exact (sum_bound hs (fun i => A c a i j) (fun i => A c b i j) (val p)
      (fun i => (hp i).le)).trans_lt (mix_lt hs (ha.col j hj) (hb.col j hj))

theorem mixEarly {a b : ℝ} {w : Low n} {c : ℕ} (hw : lowVec w)
    (ha : Early w c a) (hb : Early w c b) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Early w c (mix s a b) := by
  obtain ⟨_,_,hp,hr⟩ := vectors hw.1
  refine ⟨mixBounds ha.toBounds hb.toBounds hp hs,?_,?_,?_,?_⟩
  · intro i
    simp_rw [lineA,lineE,mix_mul]
    exact (sum_bound hs (A c a i) (A c b i) (val w.w)
      (fun j => (box_real hw.2.1 j).2.1)).trans (mix_le hs (ha.again i) (hb.again i))
  · simp_rw [lineA,lineE,mix_mul]
    exact (sum_bound hs (A c a 0) (A c b 0) (val w.w')
      (fun j => (box_real hw.2.2 j).2.1)).trans (mix_le hs ha.tight hb.tight)
  · intro i hi
    simp_rw [lineA,lineE,mix_mul]
    exact (sum_bound hs (A c a i) (A c b i) (val w.r)
      (fun j => (hr j).le)).trans_lt (mix_lt hs (ha.row i hi) (hb.row i hi))
  · rw [lineMargin,← mix_id s 0]
    exact mix_lt hs ha.good hb.good

theorem mixLate {a b : ℝ} {w : High n} {c : ℕ} (hw : highVec w)
    (ha : Late w c a) (hb : Late w c b) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Late w c (mix s a b) := by
  obtain ⟨_,_,hp,hr⟩ := vectors hw.1
  refine ⟨mixBounds ha.toBounds hb.toBounds hp hs,?_⟩
  intro i hi
  rw [lineE,mul_mix,mix_mul]
  refine le_trans ?_ (mix_le hs (ha.row i hi) (hb.row i hi))
  rw [← mix_sum]
  apply sum_le_sum
  intro j _
  rw [← mix_mul,lineA,lineB]
  apply mul_le_mul_of_nonneg_right _ (hr j).le
  apply max_le
  · refine le_trans ?_ (mix_le hs (le_max_left _ _) (le_max_left _ _))
    unfold mix
    refine (abs_add _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
  · exact mix_le hs (le_max_right _ _) (le_max_right _ _)

#print axioms mixEarly
#print axioms mixLate
end
end Gap.Grid

namespace Gap.Grid
open Finset Cutoff
open Window (mix)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n : ℕ} [NeZero n] {c : ℕ} {l : ℝ}

omit [NeZero n] in
lemma mass_pos (i : I n) : 0 < d i := by unfold d; positivity
lemma det_eq (n c : ℕ) (l : ℝ) :
    (linearization (diag d (B l)) (A c l) : Matrix (I n) (I n) ℝ).det = (M n c l).det := by
  congr 1

lemma bound_at {x y : I n → ℝ} {v w : I n → ℝ}
    (hb : ∀ i j : I n, 0 ≤ B l i j) (h : solves d (A c l) (B l) x y)
    (hv : ∀ i, 0 ≤ v i) (hl : ∀ i, v i ≤ scale x y i)
    (hw : ∀ i, scale x y i * Real.sqrt ((x i)^2+(y i)^2) ≤ w i)
    (i : I n) {g₀ : ℝ}
    (hg : (∑ j, |A c l i j| * w j) ≤ (d i + applyRow (B l) v i) * g₀) :
    Real.sqrt ((x i)^2+(y i)^2) ≤ g₀ := by
  let m (j : I n) := Real.sqrt ((x j)^2+(y j)^2)
  have hm (j : I n) : 0 ≤ m j := Real.sqrt_nonneg _
  have hm2 (j : I n) : (m j)^2 = (x j)^2+(y j)^2 := Real.sq_sqrt (by positivity)
  have row := Pivot.magnitude_row (fun j => (scale_facts x y j).1) hm hm2 h.1 h.2
  have hv0 : 0 ≤ applyRow (B l) v i := sum_nonneg fun j _ => mul_nonneg (hb i j) (hv j)
  have ht : applyRow (B l) v i ≤ applyRow (B l) (scale x y) i :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hl j) (hb i j)
  apply (mul_le_mul_iff_of_pos_left (add_pos_of_pos_of_nonneg (mass_pos i) hv0)).mp
  exact le_trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ht) (hm i))
    ((row i).trans ((sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j)
      (abs_nonneg _)).trans hg))

theorem zero {x y : I n → ℝ} {s : Low n} (hv : lowVec s) (b : Early s c l)
    (hd : 0 ≤ (M n c l).det) (h : solves d (A c l) (B l) x y) :
    x = 0 ∧ y = 0 := by
  let m (j : I n) := Real.sqrt ((x j)^2+(y j)^2)
  have hm (j : I n) : 0 ≤ m j := Real.sqrt_nonneg _
  have hm2 (j : I n) : (m j)^2 = (x j)^2+(y j)^2 := Real.sq_sqrt (by positivity)
  have hunit (i : I n) : (scale x y i)^2 * (1+(m i)^2) = 1 := by
    rw [hm2]; exact (scale_facts x y i).2.2
  have first (i : I n) : m i ≤ val s.u i := by
    refine bound_at (v := fun _ => 0) (w := fun _ => 1) b.normal h
      (fun _ => le_rfl) (fun j => (scale_facts x y j).1.le) ?_ i (by simpa [applyRow] using b.rough i)
    · intro j
      change scale x y j * m j ≤ 1
      nlinarith only [hunit j,sq_nonneg (scale x y j),sq_nonneg (scale x y j*m j-1)]
  have step {u v w : Z n} (hb : BoxOK u v w) (hu : ∀ i, m i ≤ val u i) (i : I n) :
      val v i ≤ scale x y i ∧ scale x y i * m i ≤ val w i := by
    obtain ⟨h1,h2,h3,h4⟩ := box_real hb i
    exact Pivot.box_transfer (scale_facts x y i).1 (hm i) (hunit i) (hu i) h1 h2 h3 h4
  have t1 := step hv.2.1 first
  have second (i : I n) : m i ≤ val s.u' i :=
    bound_at b.normal h (fun j => (box_real hv.2.1 j).1) (fun j => (t1 j).1)
      (fun j => (t1 j).2) i (b.again i)
  have t2 := step hv.2.2 second
  have hg : m 0 ≤ g s := bound_at b.normal h (fun j => (box_real hv.2.2 j).1)
    (fun j => (t2 j).1) (fun j => (t2 j).2) 0 b.tight
  obtain ⟨hp0,hr0,hp,hr⟩ := vectors hv.1
  exact single_coordinate (ℓ := val s.v') (A := A c l) (B := B l) (m := m) (γ := 1+g s ^ 2)
    mass_pos b.normal hp hr hp0 hr0 b.col b.row le_rfl b.good (by rw [det_eq];exact hd)
    hg (fun i => (t2 i).1) (fun i => (scale_facts x y i).1)
    (fun i => (scale_facts x y i).2.1) hm hm2 hunit h.1 h.2

theorem pair {s : High n} (hv : highVec s) (b : Late s c l) (hd : (M n c l).det < 0) :
    ∃ u : I n → ℝ, 0 < u 0 ∧ solves d (A c l) (B l) u 0 ∧ solves d (A c l) (B l) (-u) 0 := by
  obtain ⟨hp0,hr0,hp,hr⟩ := vectors hv.1
  have hV (i : I n) : 0 ≤ val s.v i := div_nonneg (Int.cast_nonneg.mpr (hv.2.2 i).1) (by norm_num)
  have hk : val s.v 0 = 0 := by norm_num [val,hv.2.1]
  have lower (i : I n) : (val s.v i)^2 * ((d i)^2 + (∑ j, |A c l i j|)^2) ≤ (d i)^2 := by
    have hh := (Int.cast_le (R := ℝ)).mpr (hv.2.2 i).2
    unfold L at hh
    push_cast at hh
    have hs : (val s.v i)^2 * (1 + (val s.u i)^2) ≤ 1 := by
      unfold val
      linarith only [hh]
    have ha := pow_le_pow_left (sum_nonneg (fun j _ => abs_nonneg _)) (b.rough i) 2
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (val s.v i)),
      mul_le_mul_of_nonneg_left hs (sq_nonneg (d i))]
  have row (i : I n) (hi : i ≠ 0) :
      (∑ j, |A c l i j| * val s.r j) < E l s.v i * val s.r i := by
    have he : 0 < E l s.v i := add_pos_of_pos_of_nonneg (mass_pos i)
      (sum_nonneg fun j _ => mul_nonneg (b.normal i j) (hV j))
    refine lt_of_le_of_lt (le_trans ?_ (b.row i hi)) ?_
    · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (hr j).le
    · exact mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left he (by norm_num)) (hr i)
  have hcon (i : I n) (hi : i ≠ 0) :
      (∑ j, if j = 0 then (0:ℝ) else max |A c l i j| (B l i j) * val s.r j) ≤
      (9/10) * E l s.v i * val s.r i := by
    refine le_trans ?_ (b.row i hi)
    apply sum_le_sum
    intro j _
    split
    · exact mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (hr j).le
    · exact le_rfl
  obtain ⟨Y,hY,h0,hz,hl,ht⟩ := continuous_tail (k := (0 : I n)) (A := A c l) (B := B l)
    mass_pos b.normal hr hV hk (fun i _ => lower i) hcon
  obtain ⟨u,hu,he⟩ := Tail.root (A := A c l) (B := B l) (V := val s.v)
    mass_pos b.normal hp hp0 b.col hr hr0 row (by rw [det_eq];exact hd)
    hY h0 hz hl (fun x i hi => sub_eq_zero.mpr (ht x i hi))
  exact ⟨u,hu,real_solves he,real_solves (opposite he)⟩

#print axioms zero
#print axioms pair
end
end Gap.Grid

/- A pair of endpoint checks at a common witness controls the full
   coupling window. All hypotheses in these wrappers are finite. -/
namespace Gap.Grid
open Finset Cutoff
open Window (mix)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {n c : ℕ} [NeZero n] {l : ℝ}

def LowPass (n c t : ℕ) [NeZero n] :=
  n ≤ 32 ∧ 0 < t ∧ ∃ s : Low n, lowVec s ∧ lowTest s c 0 ∧ lowTest s c t

def HighPass (n c : ℕ) [NeZero n] :=
  n ≤ 32 ∧ ∃ s : High n, highVec s ∧ highTest s c 0 ∧ highTest s c 200

lemma interpolate {t : ℕ} (ht : 0 < t) (hl : 0 ≤ l) (hu : l ≤ point t) :
    ∃ a ∈ Set.Icc (0:ℝ) 1, mix a (point 0) (point t) = l := by
  have hp : 0 < point t := by unfold point;positivity
  refine ⟨l / point t,⟨div_nonneg hl hp.le,(div_le_one hp).mpr hu⟩,?_⟩
  rw [mix,show point 0 = 0 by norm_num [point],mul_zero,zero_add,div_mul_cancel₀ _ hp.ne']

theorem low_zero {t : ℕ} (pass : LowPass n c t) (hl : 0 ≤ l) (hu : l ≤ point t)
    (hd : 0 ≤ (M n c l).det) {x y : I n → ℝ} (h : solves d (A c l) (B l) x y) :
    x = 0 ∧ y = 0 := by
  obtain ⟨hn,ht,s,hv,h0,h1⟩ := pass
  obtain ⟨a,ha,he⟩ := interpolate ht hl hu
  have hE := mixEarly hv (early hn h0) (early hn h1) ha
  rw [he] at hE
  exact zero hv hE hd h

lemma upper (l : ℝ) (pass : HighPass n c) (hl : 0 ≤ l) (hu : l ≤ 2) :
    ∃ s : High n, highVec s ∧ Late s c l := by
  obtain ⟨hn,s,hv,h0,h1⟩ := pass
  obtain ⟨a,ha,he⟩ := interpolate (t := 200) (by decide) hl (by norm_num [point];exact hu)
  have hE := mixLate hv (late hn h0) (late hn h1) ha
  rw [he] at hE
  exact ⟨s,hv,hE⟩

theorem upper_columns (l : ℝ) (pass : HighPass n c) (hl : 0 ≤ l) (hu : l ≤ 2) :
    ∃ p : Fin n → ℝ, (∀ i, 0 < p i) ∧ p 0 = 1 ∧ ∀ j, j ≠ 0 →
      (∑ i, |A c l i j| * p i) < diag d (B l) j * p j := by
  obtain ⟨s,hv,hE⟩ := upper l pass hl hu
  exact ⟨val s.p,(vectors hv.1).2.2.1,(vectors hv.1).1,hE.col⟩

theorem high_pair (pass : HighPass n c) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hd : (M n c l).det < 0) :
    ∃ u : I n → ℝ, 0 < u 0 ∧ solves d (A c l) (B l) u 0 ∧ solves d (A c l) (B l) (-u) 0 := by
  obtain ⟨s,hv,hE⟩ := upper l pass hl hu
  exact pair hv hE hd

#print axioms low_zero
#print axioms upper_columns
#print axioms high_pair
end
end Gap.Grid

