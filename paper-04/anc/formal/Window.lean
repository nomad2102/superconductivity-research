import WindowData

namespace Gap.Window
open Finset Separation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {s : ℝ}

def mix (s a b : ℝ) := (1-s)*a + s*b

lemma mix_le (hs : s ∈ Set.Icc (0 : ℝ) 1) {a b x y : ℝ} (h : a ≤ x) (k : b ≤ y) :
    mix s a b ≤ mix s x y :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2))
    (mul_le_mul_of_nonneg_left k hs.1)

lemma mix_lt (hs : s ∈ Set.Icc (0 : ℝ) 1) {a b x y : ℝ} (h : a < x) (k : b < y) :
    mix s a b < mix s x y := by
  rcases hs.1.eq_or_lt with e | e
  · subst s
    simpa [mix] using h
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr hs.2))
    (mul_lt_mul_of_pos_left k e)

lemma mix_id (s a : ℝ) : mix s a a = a := by unfold mix; ring
lemma mix_add (s a b c d : ℝ) : mix s a b + mix s c d = mix s (a+c) (b+d) := by
  unfold mix; ring
lemma mix_sub (s a b c d : ℝ) : mix s a b - mix s c d = mix s (a-c) (b-d) := by
  unfold mix; ring
lemma mix_mul (s a b c : ℝ) : mix s a b * c = mix s (a*c) (b*c) := by unfold mix; ring
lemma mul_mix (s a b c : ℝ) : c * mix s a b = mix s (c*a) (c*b) := by unfold mix; ring
lemma const_add_mix (s a b c : ℝ) : c + mix s a b = mix s (c+a) (c+b) := by
  unfold mix; ring
lemma mix_sum (S : Finset I) (a b : I → ℝ) :
    ∑ j ∈ S, mix s (a j) (b j) = mix s (∑ j ∈ S, a j) (∑ j ∈ S, b j) := by
  unfold mix
  rw [sum_add_distrib,← mul_sum,← mul_sum]

lemma sum_bound (hs : s ∈ Set.Icc (0 : ℝ) 1) (a b v : I → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∑ j, |mix s (a j) (b j)| * v j) ≤
      mix s (∑ j, |a j| * v j) (∑ j, |b j| * v j) := by
  rw [← mix_sum]
  apply sum_le_sum
  intro j _
  rw [← mix_mul]
  apply mul_le_mul_of_nonneg_right _ (hv j)
  unfold mix
  refine (abs_add _ _).trans ?_
  rw [abs_mul, abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]

lemma lineA (s a b : ℝ) (i j : I) :
    eisA (mix s a b) i j = mix s (eisA a i j) (eisA b i j) := by
  unfold eisA eisLag mix
  ring

lemma lineB (s a b : ℝ) (i j : I) :
    eisB (mix s a b) i j = mix s (eisB a i j) (eisB b i j) := by
  unfold eisB eisLag mix
  ring

lemma lineD (s a b : ℝ) (i : I) : D (mix s a b) i = mix s (D a i) (D b i) := by
  unfold D diag
  simp_rw [lineB,mix_sum,const_add_mix]

lemma lineE (s a b : ℝ) (i : I) : E (mix s a b) i = mix s (E a i) (E b i) := by
  unfold E applyRow
  simp_rw [lineB,mix_mul,mix_sum,const_add_mix]

lemma lineC (s a b : ℝ) (j : I) : C (mix s a b) j = mix s (C a j) (C b j) := by
  unfold C pivotCost
  simp_rw [lineB,mul_mix,mix_sum]

lemma lineMargin (s a b : ℝ) : margin (mix s a b) = mix s (margin a) (margin b) := by
  unfold margin F
  simp_rw [lineD,lineC,mul_mix,mix_mul,mix_add,mix_mul,mix_sum,mul_mix,mix_sub]

theorem combine {a b : ℝ} (ha : Conditions a) (hb : Conditions b)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : Conditions (mix s a b) := by
  constructor
  · intro i j
    rw [lineB,← mix_id s 0]
    exact mix_le hs (ha.normal i j) (hb.normal i j)
  · intro i
    simp_rw [lineA]
    have h := sum_bound hs (eisA a i) (eisA b i) (fun _ => 1) (fun _ => zero_le_one)
    simp only [mul_one] at h
    exact h.trans ((mix_le hs (ha.rough i) (hb.rough i)).trans_eq (mix_id _ _))
  · simp_rw [lineA,lineE,mix_mul]
    exact (sum_bound hs (eisA a 0) (eisA b 0) (val W)
      (fun i => (vector_real i).2.2.2.1)).trans (mix_le hs ha.tight hb.tight)
  · intro j hj
    simp_rw [lineA,lineD,mix_mul]
    exact (sum_bound hs (fun i => eisA a i j) (fun i => eisA b i j) (val P)
      (fun i => (vector_real i).1.le)).trans_lt (mix_lt hs (ha.col j hj) (hb.col j hj))
  · intro i hi
    simp_rw [lineA,lineE,mix_mul]
    exact (sum_bound hs (eisA a i) (eisA b i) (val R)
      (fun j => (vector_real j).2.1.le)).trans_lt (mix_lt hs (ha.row i hi) (hb.row i hi))
  · rw [lineMargin,← mix_id s 0]
    exact mix_lt hs ha.good hb.good

theorem closed_window {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1157 / 1000) : Conditions l := by
  have h : l/(1157/1000) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by norm_num : (0:ℝ) < 1157/1000)).mpr hu⟩
  have hh := combine (endpoint 0 checked.1) (endpoint high checked.2) h
  rwa [show mix (l / (1157/1000)) (point 0) (point high) = l by
    unfold point high mix; push_cast; ring] at hh

#print axioms combine
#print axioms closed_window
end
end Gap.Window
