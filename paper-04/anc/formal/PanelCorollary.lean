import AppliedBall
import AppliedSigned
import PanelMeaning
import PanelData

/- The panel describes the finite systems via rounded integer kernels.
   The implications below separate the checked inequalities from the
   remaining hypotheses about dense products and Newton error estimates. -/
namespace Gap.Panel
open Finset Matrix Metric
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

def Case.freqReal (c : Case) (i : Fin c.dim) : ℝ := c.d i
def Case.aReal (c : Case) (i j : Fin c.dim) : ℝ := (c.A i j : ℝ) / S
def Case.bReal (c : Case) (i j : Fin c.dim) : ℝ := (c.B i j : ℝ) / S
def Case.dos (c : Case) (i : Fin c.dim) : ℝ :=
  if c.model < 11 then 1 else
    if i.val % 3 = 0 then 412 else if i.val % 3 = 1 then 104 else 249

variable {c : Case} {rs clips : List ℕ} {p q D maxX maxL : ℕ}

lemma freq_pos (c : Case) (i : Fin c.dim) : 0 < c.freqReal i := by
  unfold Case.freqReal Case.d
  positivity

lemma dos_pos (c : Case) (i : Fin c.dim) : 0 < c.dos i := by
  unfold Case.dos
  split_ifs <;> norm_num

/-- Uniform nonnegativity of the normal matrix including independent errors
    of one integer unit in each of its two contributing lags. -/
theorem perturbed_normal (hc : c ∈ panel) (i j : Fin c.dim) {b : ℝ}
    (hb : |b - c.bReal i j| ≤ 2/(S:ℝ)) : 0 ≤ b := by
  have hu : 1 ≤ c.cert.units := by
    have h := (Case.data (checked c hc)).2.2.2
    cases e : c.cert with
    | zero p rows q clips =>
      rw [e] at h
      simp only [Cert.valid,Bool.and_eq_true,decide_eq_true_eq] at h
      exact le_trans h.1.1.1.1 (le_max_left p q)
    | root => exact le_rfl
  have hm : (2:ℝ) * c.cert.units ≤ (c.B i j : ℝ) := by
    exact_mod_cast normal_margin (checked c hc) i j
  have hu' : (1:ℝ) ≤ c.cert.units := by exact_mod_cast hu
  have hl : (2:ℝ)/S ≤ c.bReal i j :=
    div_le_div_of_nonneg_right (by linarith) Root.S_pos.le
  linarith only [hl,(abs_le.mp hb).1]

def balance (d w : Fin c.dim → ℝ) (B : Fin c.dim → Fin c.dim → ℝ)
    (i : Fin c.dim) : ℝ :=
  w i * Gap.diag d B i - ∑ k, w k * B k i

def rowMargin (c : Case) (R : Matrix (Fin c.dim) (Fin c.dim) ℝ)
    (A B : Fin c.dim → Fin c.dim → ℝ) (i : Fin c.dim) :=
  Dominance.margin (Applied.congruence R (Applied.weight c.freqReal c.dos A B)) i

/-- These two product identities are checked in the external matrix replay. -/
structure SignedProducts (c : Case) (rs : List ℕ) (R : Matrix (Fin c.dim) (Fin c.dim) ℝ) : Prop where
  balance_eq (i : Fin c.dim) :
    (S:ℝ) * balance (c := c) c.freqReal c.dos c.bReal i =
    (Signed.weightedDiag (row rs i):ℝ) - Signed.column (row rs i)
  margin_eq (i : Fin c.dim) :
    (S:ℝ) * rowMargin c R c.aReal c.bReal i =
    (Signed.twiceDiag (row rs i):ℝ) - Signed.absSum (row rs i)

theorem zero_of_products (hc : c ∈ panel) (he : c.cert = .zero p rs q clips)
    (R : Matrix (Fin c.dim) (Fin c.dim) ℝ) (hp : SignedProducts c rs R)
    {x y : Fin c.dim → ℝ} (h : solves c.freqReal c.aReal c.bReal x y) :
    x = 0 ∧ y = 0 := by
  have hr := (signed_rows (checked c hc) he).2.2.1
  refine Applied.signed_panel R (freq_pos c) (fun i j => perturbed_normal hc i j ?_)
    (dos_pos c) ?_ ?_ h
  · rw [sub_self,abs_zero]
    exact div_nonneg (by norm_num) Root.S_pos.le
  · intro i
    have hi : Signed.column (row rs i) ≤ Signed.weightedDiag (row rs i) :=
      le_trans (Nat.le_add_right _ _) (hr i).1
    have ht : (0:ℝ) ≤ (S:ℝ) * balance (c := c) c.freqReal c.dos c.bReal i := by
      rw [hp.balance_eq]
      exact sub_nonneg.mpr (by exact_mod_cast hi)
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht Root.S_pos)
  · intro i
    have hi : Signed.absSum (row rs i) < Signed.twiceDiag (row rs i) :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (hr i).2
    have ht : (0:ℝ) < (S:ℝ) * rowMargin c R c.aReal c.bReal i := by
      rw [hp.margin_eq]
      exact sub_pos.mpr (by exact_mod_cast hi)
    exact pos_of_mul_pos_right ht Root.S_pos.le

def clipWeight {m : ℕ} (clips : List ℕ) (i : Fin m) : ℝ :=
  Clip.weight (row clips i)

/-- Identity obtained by multiplying the comparison by S·lcm(d)·vᵢ·dᵢ. -/
def ClippedProducts (c : Case) (clips : List ℕ) : Prop :=
  ∀ i : Fin c.dim, (Clip.cost (row clips i):ℝ) =
    (Clip.cap (row clips i):ℝ) *
    ∑ j, max (|c.aReal i j / c.freqReal j| * (clipWeight clips j / clipWeight clips i) -
      c.bReal i j / c.freqReal i) 0

theorem clipped_of_products (hc : c ∈ panel) (he : c.cert = .zero p rs q clips)
    (hq : 0 < q) (hp : ClippedProducts c clips) {h : ℝ}
    (s : Solution c.freqReal c.aReal c.bReal h) : s.gap = 0 := by
  have hr := ((signed_rows (checked c hc) he).2.2.2 hq).2
  apply s.positive (v := clipWeight clips)
  · intro i j
    apply perturbed_normal hc
    rw [sub_self,abs_zero]
    exact div_nonneg (by norm_num) Root.S_pos.le
  · intro i
    unfold clipWeight
    exact_mod_cast (hr i).1
  · intro i
    have hi : Clip.cost (row clips i) < Clip.cap (row clips i) :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (hr i).2
    have ht : (Clip.cost (row clips i):ℝ) < Clip.cap (row clips i) := by exact_mod_cast hi
    have hpos : (0:ℝ) < Clip.cap (row clips i) := lt_of_le_of_lt (by positivity) ht
    apply (mul_lt_mul_iff_of_pos_left hpos).mp
    rw [mul_one,← hp i]
    exact ht

def equation {m : ℕ} (d : Fin m → ℝ) (A B : Fin m → Fin m → ℝ)
    (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  (d i + applyRow B (scale x 0) i) * x i -
    applyRow A (fun j => scale x 0 j * x j) i

lemma equation_iff {m : ℕ} {d x : Fin m → ℝ} {A B : Fin m → Fin m → ℝ} :
    equation d A B x = 0 ↔ solves d A B x 0 := by
  constructor
  · intro h
    exact ⟨fun i => sub_eq_zero.mp (congrFun h i),fun i => by simp [applyRow]⟩
  · intro h
    exact funext fun i => sub_eq_zero.mpr (h.1 i)

def proposal {m : ℕ} (rs : List ℕ) (i : Fin m) := Root.center (row rs i)

/-- Analytic error bounds that the external integer budgets must represent. -/
structure NewtonBounds {m : ℕ} (D : ℕ) (rs : List ℕ) (R : Matrix (Fin m) (Fin m) ℝ)
    (f : (Fin m → ℝ) → Fin m → ℝ) : Prop where
  displacement (i : Fin m) :
    dist (Applied.step R f (proposal rs) i) (proposal rs i) ≤ Root.displacement (row rs i)
  lip (x : Fin m → ℝ) (hx : x ∈ closedBall (proposal rs) (1/(D:ℝ)))
      (y : Fin m → ℝ) (hy : y ∈ closedBall (proposal rs) (1/(D:ℝ))) (i : Fin m) :
    dist (Applied.step R f x i) (Applied.step R f y i) ≤ Root.lip D (row rs i) * dist x y

theorem nonzero_of_bounds (hc : c ∈ panel) (he : c.cert = .root D maxX maxL rs)
    (A B : Fin c.dim → Fin c.dim → ℝ) (R : Matrix (Fin c.dim) (Fin c.dim) ℝ)
    (hb : NewtonBounds D rs R (equation c.freqReal A B)) :
    ∃ x ∈ closedBall (proposal rs) (1/(D:ℝ)), x ≠ 0 ∧ solves c.freqReal A B x 0 ∧
      ∀ y ∈ closedBall (proposal rs) (1/(D:ℝ)), solves c.freqReal A B y 0 → y = x := by
  obtain ⟨hD,_,hne,hrow,_⟩ := Root.root_rows (checked c hc) he
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  obtain ⟨x,hx,hx',hf,hu⟩ := Applied.local_root
    (c := proposal rs) (H := fun i => Root.displacement (row rs i))
    (q := fun i => Root.lip D (row rs i)) (r := 1/(D:ℝ))
    R (equation c.freqReal A B) (div_pos zero_lt_one hd) hne
    (fun i => (hrow i).2.1) hb.displacement (fun i => (hrow i).2.2) hb.lip
  exact ⟨x,hx,hx',equation_iff.mp hf,fun y hy he' => hu y hy (equation_iff.mpr he')⟩

#print axioms perturbed_normal
#print axioms zero_of_products
#print axioms clipped_of_products
#print axioms equation_iff
#print axioms nonzero_of_bounds

end
end Gap.Panel
