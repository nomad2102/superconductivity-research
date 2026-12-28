import Gap

/- Exact-arithmetic enclosure for the finite signed comparison. -/
namespace Gap.Bounds
open Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {ι : Type*} [Fintype ι] {d : ι → ℝ}
    {A B : ι → ι → ℝ} {h : ℝ}

structure Box (ι : Type*) where
  x : ι → ℝ
  lo : ι → ℝ
  g : ι → ℝ

/-- Algebraic specification of lo = 1/sqrt(1+g²) and x = g*lo. -/
def Normal (b : Box ι) : Prop := ∀ i, 0 ≤ b.lo i ∧
  b.x i = b.g i * b.lo i ∧ (b.x i)^2 + (b.lo i)^2 = 1

def mass (d : ι → ℝ) (B : ι → ι → ℝ) (t : ι → ℝ) (i : ι) :=
  d i + applyRow B t i

def mag (A : ι → ι → ℝ) (i j : ι) := |A i j|

def ordinary (d : ι → ℝ) (A B : ι → ι → ℝ) (b : Box ι) (i : ι) :=
  applyRow (mag A) b.x i / mass d B b.lo i

def Valid (s : Solution d A B h) (b : Box ι) : Prop :=
  ∀ i, 0 ≤ b.lo i ∧ b.lo i ≤ s.tau i ∧ |s.coord i| ≤ b.x i

def Covers (s : Solution d A B h) (g : ι → ℝ) : Prop :=
  ∀ i, |s.coord i| ≤ g i * s.tau i

def Trace (F : Box ι → ι → ℝ) (q : ℕ → Box ι) (n : ℕ) : Prop :=
  ∀ k < n, (q (k+1)).g = F (q k) ∧ Normal (q (k+1))

variable {s : Solution d A B h} {b : Box ι}

lemma bounds_scalar {u t x l g : ℝ}
    (ht : 0 < t) (hn : u^2 + t^2 = 1) (hl : 0 ≤ l)
    (hx : x = g*l) (hn' : x^2 + l^2 = 1) (hc : |u| ≤ g*t) :
    l ≤ t ∧ |u| ≤ x := by
  have hg : 0 ≤ g := by
    by_contra! H
    exact (mul_neg_of_neg_of_pos H ht).not_le ((abs_nonneg _).trans hc)
  have hxt : 0 ≤ x := hx.symm ▸ mul_nonneg hg hl
  have hu : u^2 ≤ (g*t)^2 := by
    have hp := pow_le_pow_left (abs_nonneg u) hc 2
    rwa [sq_abs] at hp
  have hlt : l ≤ t := by
    by_contra! hbad
    have hlt' : t^2 < l^2 := by nlinarith
    have ha := mul_le_mul_of_nonneg_left hlt'.le (sq_nonneg g)
    rw [hx] at hn'
    linarith only [ha, hn, hn', hu, hlt']
  refine ⟨hlt, ?_⟩
  have hz : l^2 ≤ t^2 := pow_le_pow_left hl hlt 2
  have haa : |u|^2 ≤ x^2 := by rw [sq_abs]; linarith
  by_contra! hbad
  nlinarith only [hbad, hxt, haa]

theorem tighten (hn : Normal b) (hc : Covers s b.g) : Valid s b := by
  intro i
  obtain ⟨hl,hx,hq⟩ := hn i
  exact ⟨hl, bounds_scalar (s.tau_pos i) (s.norm i) hl hx hq (hc i)⟩

lemma mass_pos (hd : ∀ i, 0 < d i) (hB : ∀ i j, 0 ≤ B i j)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) (i : ι) : 0 < mass d B v i :=
  add_pos_of_pos_of_nonneg (hd i) (sum_nonneg fun j _ => mul_nonneg (hB i j) (hv j))

lemma mass_le (d : ι → ℝ) (hB : ∀ i j, 0 ≤ B i j)
    {v z : ι → ℝ} (hv : ∀ i, v i ≤ z i) (i : ι) :
    mass d B v i ≤ mass d B z i :=
  add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hv j) (hB i j))

lemma mass_diag (s : Solution d A B h) (hB : ∀ i j, 0 ≤ B i j) (i : ι) :
    mass d B s.tau i ≤ diag d B i :=
  add_le_add le_rfl (sum_le_sum fun j _ => mul_le_of_le_one_right (hB i j) (s.tau_le j))

lemma row_le {M U : ι → ι → ℝ} {u x : ι → ℝ}
    (hm : ∀ i j, |M i j| ≤ U i j) (hx : ∀ i, |u i| ≤ x i) (i : ι) :
    |applyRow M u i| ≤ applyRow U x i := by
  unfold applyRow
  refine (abs_sum_le_sum_abs (fun j => M i j * u j) univ).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul (hm i j) (hx j) (abs_nonneg _) ((abs_nonneg _).trans (hm i j))

lemma cover_by (hB : ∀ i j, 0 ≤ B i j) (hb : Valid s b)
    {N : ι → ℝ} (hN : ∀ i, |applyRow A s.coord i| ≤ N i) :
    Covers s (fun i => N i / mass d B b.lo i) := by
  intro i
  have hpos := mass_pos s.dpos hB (fun j => (hb j).1) i
  have hs := mass_pos s.dpos hB (fun j => (s.tau_pos j).le) i
  have hm := mass_le d hB (fun j => (hb j).2.1) i
  have he : applyRow A s.coord i * s.tau i = mass d B s.tau i * s.coord i := s.normalized i
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  calc
    _ ≤ |s.coord i| * mass d B s.tau i :=
      mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    _ = |mass d B s.tau i * s.coord i| := by rw [abs_mul, abs_of_pos hs, mul_comm]
    _ = |applyRow A s.coord i| * s.tau i := by rw [← he, abs_mul, abs_of_pos (s.tau_pos i)]
    _ ≤ N i * s.tau i := mul_le_mul_of_nonneg_right (hN i) (s.tau_pos i).le
    _ = _ := by rw [mul_right_comm (N i / _), div_mul_cancel₀ _ hpos.ne']

lemma ordinary_step (hB : ∀ i j, 0 ≤ B i j) (hb : Valid s b) :
    Covers s (ordinary d A B b) :=
  cover_by hB hb (N := applyRow (mag A) b.x)
    (row_le (M := A) (U := mag A) (fun _ _ => le_rfl) (fun j => (hb j).2.2))

def Start (b : Box ι) : Prop := ∀ i, b.x i = 1 ∧ b.lo i = 0

lemma initial (s : Solution d A B h) (hb : Start b) : Valid s b := by
  intro i
  rw [(hb i).1, (hb i).2]
  refine ⟨le_rfl, (s.tau_pos i).le, ?_⟩
  rw [abs_le]
  constructor <;> linarith only [s.norm i, sq_nonneg (s.tau i),
    sq_nonneg (s.coord i - 1), sq_nonneg (s.coord i + 1)]

theorem ordinary_valid (s : Solution d A B h) (hB : ∀ i j, 0 ≤ B i j)
    (q : ℕ → Box ι) (start : Start (q 0)) (n : ℕ)
    (run : Trace (ordinary d A B) q n) : Valid s (q n) := by
  induction n with
  | zero => exact initial s start
  | succ n ih =>
    have prev := ih (fun k hk => run k (Nat.lt_succ_of_lt hk))
    obtain ⟨eq, norm⟩ := run n (Nat.lt_succ_self n)
    apply tighten norm
    rw [eq]
    exact ordinary_step hB prev

def lower (d : ι → ℝ) (B : ι → ι → ℝ) (base : Box ι) (k : ι) :=
  base.lo k / diag d B k
def upper (d : ι → ℝ) (B : ι → ι → ℝ) (base : Box ι) (k : ι) :=
  1 / mass d B base.lo k
def mid (d : ι → ℝ) (B : ι → ι → ℝ) (base : Box ι) (k : ι) :=
  (lower d B base k + upper d B base k) / 2
def rad (d : ι → ℝ) (B : ι → ι → ℝ) (base : Box ι) (k : ι) :=
  (upper d B base k - lower d B base k) / 2
def scale (s : Solution d A B h) (k : ι) :=
  s.tau k / mass d B s.tau k

def pair (A : ι → ι → ℝ) (z : ι → ℝ) (i j : ι) :=
  ∑ k, A i k * z k * A k j

def majorant (d : ι → ℝ) (A B : ι → ι → ℝ) (base : Box ι) (i j : ι) :=
  |pair A (mid d B base) i j| + pair (mag A) (rad d B base) i j

lemma scale_interval (hB : ∀ i j, 0 ≤ B i j) (hb : Valid s b) (k : ι) :
    |scale s k - mid d B b k| ≤ rad d B b k := by
  have h0 := mass_pos s.dpos hB (fun j => (hb j).1) k
  have hs := mass_pos s.dpos hB (fun j => (s.tau_pos j).le) k
  have hD := diag_pos s.dpos hB k
  have hlo : lower d B b k ≤ scale s k := by
    unfold lower scale
    rw [div_le_div_iff hD hs]
    exact mul_le_mul (hb k).2.1 (mass_diag s hB k) hs.le (s.tau_pos k).le
  have hhi : scale s k ≤ upper d B b k := by
    unfold scale upper
    rw [div_le_div_iff hs h0]
    exact mul_le_mul (s.tau_le k) (mass_le d hB (fun j => (hb j).2.1) k) h0.le zero_le_one
  unfold mid rad
  rw [abs_le]
  constructor <;> linarith only [hlo, hhi]

lemma pair_bound (A : ι → ι → ℝ) {z c r : ι → ℝ}
    (hz : ∀ k, |z k - c k| ≤ r k) (i j : ι) :
    |pair A z i j| ≤ |pair A c i j| + pair (mag A) r i j := by
  have hd : pair A z i j = pair A c i j + pair A (fun k => z k - c k) i j := by
    unfold pair
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [hd]
  refine (abs_add _ _).trans (add_le_add le_rfl ?_)
  unfold pair mag
  refine (abs_sum_le_sum_abs (fun k => A i k * (z k - c k) * A k j) univ).trans
    (sum_le_sum ?_)
  intro k _
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hz k) (abs_nonneg _))
    (abs_nonneg _)

lemma paired_mul (A : ι → ι → ℝ) (z u : ι → ℝ) (i : ι) :
    applyRow A (fun k => z k * applyRow A u k) i = applyRow (pair A z) u i := by
  unfold applyRow pair
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

lemma substitute (s : Solution d A B h) (hB : ∀ i j, 0 ≤ B i j) (i : ι) :
    applyRow A s.coord i = applyRow (pair A (scale s)) s.coord i := by
  have he (k : ι) : s.coord k = scale s k * applyRow A s.coord k := by
    have hp := mass_pos s.dpos hB (fun j => (s.tau_pos j).le) k
    unfold scale
    rw [div_mul_eq_mul_div, eq_div_iff hp.ne', mul_comm, mul_comm (s.tau k)]
    exact (s.normalized k).symm
  rw [← paired_mul]
  exact congrArg (fun u => applyRow A u i) (funext he)

theorem two_step {base : Box ι} (hB : ∀ i j, 0 ≤ B i j)
    (fixedBase : Valid s base) (hb : Valid s b) (i : ι) :
    |applyRow A s.coord i| ≤ applyRow (majorant d A B base) b.x i := by
  rw [substitute s hB i]
  exact row_le (M := pair A (scale s)) (U := majorant d A B base)
    (pair_bound A (scale_interval hB fixedBase)) (fun j => (hb j).2.2) i

def refined (d : ι → ℝ) (A B : ι → ι → ℝ) (base b : Box ι) (i : ι) :=
  min (b.g i) (min (applyRow (majorant d A B base) b.x i) (applyRow (mag A) b.x i)
    / mass d B b.lo i)

lemma refine_step {base : Box ι} (hB : ∀ i j, 0 ≤ B i j)
    (fixedBase : Valid s base) (hb : Valid s b) (hg : Covers s b.g) :
    Covers s (refined d A B base b) := by
  let N := fun i => min (applyRow (majorant d A B base) b.x i) (applyRow (mag A) b.x i)
  have hN (i : ι) : |applyRow A s.coord i| ≤ N i :=
    le_min (two_step hB fixedBase hb i)
      (row_le (M := A) (U := mag A) (fun _ _ => le_rfl) (fun j => (hb j).2.2) i)
  have hc := cover_by hB hb hN
  intro i
  change _ ≤ min (b.g i) (N i / mass d B b.lo i) * _
  rcases le_total (b.g i) (N i / mass d B b.lo i) with le | ge
  · rw [min_eq_left le]
    exact hg i
  · rw [min_eq_right ge]
    exact hc i

theorem refined_valid (hB : ∀ i j, 0 ≤ B i j)
    (q : ℕ → Box ι) (hb : Valid s (q 0)) (hg : Covers s (q 0).g)
    (n : ℕ) (run : Trace (refined d A B (q 0)) q n) :
    Valid s (q n) ∧ Covers s (q n).g := by
  induction n with
  | zero => exact ⟨hb,hg⟩
  | succ n ih =>
    have prev := ih (fun k hk => run k (Nat.lt_succ_of_lt hk))
    obtain ⟨eq, norm⟩ := run n (Nat.lt_succ_self n)
    have hc : Covers s (q (n+1)).g := by
      rw [eq]
      exact refine_step hB hb prev.1 prev.2
    exact ⟨tighten norm hc, hc⟩

/-- Any positive count of ordinary steps followed by any number of refined
    steps using a single frozen two-step matrix. -/
theorem after_steps (s : Solution d A B h) (hB : ∀ i j, 0 ≤ B i j)
    (q r : ℕ → Box ι) (m n : ℕ) (start : Start (q 0))
    (warmup : Trace (ordinary d A B) q (m+1))
    (link : r 0 = q (m+1)) (run : Trace (refined d A B (r 0)) r n)
    (i : ι) : |s.gap i| ≤ (r n).g i * (h * d i) := by
  have prev := ordinary_valid s hB q start m
    (fun k hk => warmup k (Nat.lt_succ_of_lt hk))
  obtain ⟨eq, norm⟩ := warmup m (Nat.lt_succ_self m)
  have hg : Covers s (r 0).g := by
    rw [link, eq]
    exact ordinary_step hB prev
  have hb : Valid s (r 0) := by
    apply tighten _ hg
    rwa [link]
  have hp := (refined_valid hB r hb hg n run).2 i
  unfold Solution.coord Solution.tau at hp
  rw [abs_div, abs_of_pos (s.Rpos i), ← mul_div_assoc] at hp
  have hh := mul_le_mul_of_nonneg_right hp (s.Rpos i).le
  rwa [div_mul_cancel₀ _ (s.Rpos i).ne', div_mul_cancel₀ _ (s.Rpos i).ne'] at hh

/-- The signed exclusion with an explicit finite enclosure trace. -/
theorem exclude (s : Solution d A B h) (hB : ∀ i j, 0 ≤ B i j)
    (q r : ℕ → Box ι) (m n : ℕ) (start : Start (q 0))
    (warmup : Trace (ordinary d A B) q (m+1))
    (link : r 0 = q (m+1)) (run : Trace (refined d A B (r 0)) r n)
    (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 < (r n).g i)
    (hbal : ∀ j, (∑ i, w i * B i j) ≤ w j * diag d B j)
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < energy d w (r n).g A B x) :
    s.gap = 0 :=
  s.signed hB hw hg hbal hpos (after_steps s hB q r m n start warmup link run)

#print axioms tighten
#print axioms ordinary_valid
#print axioms two_step
#print axioms refined_valid
#print axioms after_steps
#print axioms exclude

end
end Gap.Bounds
