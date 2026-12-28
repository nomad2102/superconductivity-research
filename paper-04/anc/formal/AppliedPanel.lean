import AppliedVariation
import PanelCorollary

/- A finite certificate at the proposed center supplies the required
   estimate throughout the box. Matrix products are separate evidence. -/
namespace Gap.Panel
open Finset Metric Applied
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

variable {c : Case} {D maxX maxL : ℕ} {rs : List ℕ} {m : ℕ}

def centerBudget (r : ℕ) : ℝ := Root.Q r / ((S:ℝ)*(P:ℝ)^4)
def variationBudget (r : ℕ) : ℝ := Root.U r / ((S:ℝ)*(P:ℝ)^2)

structure CenterBounds (rs : List ℕ) (d : Fin m → ℝ) (A B : Fin m → Fin m → ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : Prop where
  displacement (i : Fin m) :
    |(R *ᵥ force d A B (proposal rs)) i| ≤ Root.displacement (row rs i)
  linear (h : Fin m → ℝ) (i : Fin m) :
    |h i - (R *ᵥ jac d A B (proposal rs) h) i| ≤ centerBudget (row rs i) * ‖h‖
  change (i : Fin m) :
    (∑ j, |R i j| * ell A B (proposal rs) j) ≤ variationBudget (row rs i)

lemma eq_force (d : Fin m → ℝ) (A B : Fin m → Fin m → ℝ) :
    equation d A B = force d A B := by
  funext x i
  have ht : scale x 0 = tauR x := by funext j; simp [scale,tauR]
  simp only [equation,force,ht]

theorem full_ball {d : Fin m → ℝ} {A B : Fin m → Fin m → ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hd : 0 < (D:ℝ))
    (hb : CenterBounds rs d A B R) : NewtonBounds D rs R (equation d A B) := by
  rw [eq_force]
  constructor
  · intro i
    rw [Real.dist_eq,step,Pi.sub_apply,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact hb.displacement i
  · intro x hx y hy i
    have hq : Root.lip D (row rs i) =
        centerBudget (row rs i) + variationBudget (row rs i) * (1/(D:ℝ)) := by
      unfold Root.lip centerBudget variationBudget
      simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
      ring
    rw [hq]
    exact step_lip (by positivity) hb.linear hb.change hx hy i

theorem nonzero_of_center (hc : c ∈ panel) (he : c.cert = .root D maxX maxL rs)
    (A B : Fin c.dim → Fin c.dim → ℝ) (R : Matrix (Fin c.dim) (Fin c.dim) ℝ)
    (hb : CenterBounds rs c.freqReal A B R) :
    ∃ x ∈ closedBall (proposal rs) (1/(D:ℝ)), x ≠ 0 ∧ solves c.freqReal A B x 0 ∧
      ∀ y ∈ closedBall (proposal rs) (1/(D:ℝ)), solves c.freqReal A B y 0 → y = x := by
  obtain ⟨hD,_,_,_,_⟩ := Root.root_rows (checked c hc) he
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  exact nonzero_of_bounds hc he A B R (full_ball hd hb)

def ProductBounds (c : Case) : Prop :=
  match c.cert with
  | .zero _ rows _ _ => ∃ R, SignedProducts c rows R
  | .root _ _ _ rows => ∃ R, CenterBounds rows c.freqReal c.aReal c.bReal R

def Correct (c : Case) : Prop :=
  if c.zero then
    ∀ x y, solves c.freqReal c.aReal c.bReal x y → x = 0 ∧ y = 0
  else
    ∃ x, x ≠ 0 ∧ solves c.freqReal c.aReal c.bReal x 0

/-- The arithmetic premises for a particular case are explicit. No
    assumption on solver convergence or numerical uniqueness enters. -/
theorem by_case (hc : c ∈ panel) (h : ProductBounds c) : Correct c := by
  unfold ProductBounds at h
  unfold Correct Case.zero
  cases he : c.cert with
  | zero p rows q clips =>
    rw [he] at h
    obtain ⟨R,hR⟩ := h
    exact fun _ _ hs => zero_of_products hc he R hR hs
  | root D maxX maxL rows =>
    rw [he] at h
    obtain ⟨R,hR⟩ := h
    obtain ⟨x,_,hn,hs,_⟩ := nonzero_of_center hc he _ _ R hR
    exact ⟨x,hn,hs⟩

theorem classified (h : ∀ z ∈ panel, ProductBounds z) :
    totals panel = (210,110,100,90) ∧ ∀ z ∈ panel, Correct z :=
  ⟨complete,fun z hz => by_case hz (h z hz)⟩

#print axioms by_case
#print axioms classified
#print axioms full_ball
#print axioms nonzero_of_center
end
end Gap.Panel