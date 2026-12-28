import AppliedBall
import Mathlib.Tactic.Abel
import PivotSpinBase
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue

/- Scalar divided differences for the unscaled real gap equation.
   In a ball of radius r the errors in both derivatives are at most 3r. -/
namespace Gap.Applied
open Spin Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def u (x : ℝ) := tau x * x
def dt (x : ℝ) := -(tau x * tau x * u x)
def du (x : ℝ) := tau x * tau x * tau x

lemma dtau (x : ℝ) : HasDerivAt tau (dt x) x := by
  have h1 : (1 + x ^ 2) ≠ 0 := by positivity
  have h2 : Real.sqrt (1 + x ^ 2) ≠ 0 := by positivity
  have h := (((hasDerivAt_id' x).pow 2).const_add (1:ℝ)).sqrt h1
  have h' := (hasDerivAt_const x (1:ℝ)).div h h2
  convert h' using 1
  simp only [dt,u,tau]
  norm_num
  field_simp
  ring

lemma dunit (x : ℝ) : HasDerivAt u (du x) x := by
  have he : du x = dt x * x + tau x * 1 := by
    unfold du dt u
    linarith only [congrArg (fun z => tau x * z) (tau_unit x)]
  rw [he]
  exact (dtau x).mul (hasDerivAt_id' x)

lemma mvt (f g : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (g t) t)
    {x y c r : ℝ} (hx : |x-c| ≤ r) (hy : |y-c| ≤ r) :
    ∃ z, |z-c| ≤ r ∧ f x - f y = g z * (x-y) := by
  have h (a b : ℝ) (ha : |a-c| ≤ r) (hb : |b-c| ≤ r) (hlt : a < b) :
      ∃ z, |z-c| ≤ r ∧ f b - f a = g z * (b-a) := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope f g hlt
      (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
    refine ⟨z,abs_le.mpr ⟨by linarith only [(abs_le.mp ha).1,hz.1],
      by linarith only [(abs_le.mp hb).2,hz.2]⟩,?_⟩
    exact ((eq_div_iff (sub_pos.mpr hlt).ne').mp he).symm
  rcases lt_trichotomy x y with he|he|he
  · obtain ⟨z,hz,hf'⟩ := h x y hx hy he
    exact ⟨z,hz,by linarith only [hf']⟩
  · subst y
    exact ⟨x,hx,by simp⟩
  · exact h y x hy hx he

lemma tau_abs (x : ℝ) : |tau x| ≤ 1 := by rw [abs_of_pos (tau_pos x)];exact tau_le x

lemma product {a b c d x y r : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (ha : |a-c| ≤ x) (hd : |b-d| ≤ y) (h : x+y ≤ r) : |a*b-c*d| ≤ r := by
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring]
  refine (abs_add _ _).trans ((add_le_add ?_ ?_).trans h)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hb).trans ha
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hd

lemma product_small {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) : a*b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hb'

lemma lips (x y : ℝ) : |tau x-tau y| ≤ |x-y| ∧ |u x-u y| ≤ |x-y| := by
  have hdt (z : ℝ) : |dt z| ≤ 1 := by
    rw [dt,abs_neg,abs_mul,abs_mul]
    exact product_small (product_small (tau_abs z) (abs_nonneg _) (tau_abs z))
      (abs_nonneg _) (im_le z)
  have hdu (z : ℝ) : |du z| ≤ 1 := by
    rw [du,abs_mul,abs_mul]
    exact product_small (product_small (tau_abs z) (abs_nonneg _) (tau_abs z))
      (abs_nonneg _) (tau_abs z)
  have hh (f g : ℝ → ℝ) (hf : ∀ z, HasDerivAt f (g z) z) (hg : ∀ z, |g z| ≤ 1) :
      |f x-f y| ≤ |x-y| := by
    obtain ⟨z,_,he⟩ := mvt f g hf (x:=x) (y:=y) (c:=y) (r:=|x-y|) le_rfl
      (by rw [sub_self,abs_zero];exact abs_nonneg _)
    rw [he,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hg z)
  exact ⟨hh _ _ dtau hdt,hh _ _ dunit hdu⟩

lemma slopes {z c r : ℝ} (hz : |z-c| ≤ r) :
    |dt z-dt c| ≤ 3*r ∧ |du z-du c| ≤ 3*r := by
  have ht := (lips z c).1.trans hz
  have hu := (lips z c).2.trans hz
  have h2 := product (tau_abs z) (tau_abs c) ht ht le_rfl
  have hm : |tau c*tau c| ≤ 1 := by
    rw [abs_mul]
    exact product_small (tau_abs c) (abs_nonneg _) (tau_abs c)
  constructor
  · rw [dt,dt,neg_sub_neg,abs_sub_comm]
    exact product (im_le z) hm h2 hu (by linarith)
  · exact product (tau_abs z) hm h2 ht (by linarith)

theorem scalar {x y c r : ℝ} (hx : |x-c| ≤ r) (hy : |y-c| ≤ r) :
    |tau x - tau y - dt c * (x-y)| ≤ 3*r*|x-y| ∧
    |u x - u y - du c * (x-y)| ≤ 3*r*|x-y| := by
  obtain ⟨z,hz,he⟩ := mvt _ _ dtau hx hy
  obtain ⟨v,hv,hv'⟩ := mvt _ _ dunit hx hy
  rw [he,hv',← sub_mul,← sub_mul,abs_mul,abs_mul]
  exact ⟨mul_le_mul_of_nonneg_right (slopes hz).1 (abs_nonneg _),
    mul_le_mul_of_nonneg_right (slopes hv).2 (abs_nonneg _)⟩

#print axioms scalar
end
end Gap.Applied


/- Control the map f on the whole box using only its value at the center,
   the Jacobian there and absolute row sums. -/
namespace Gap.Applied
open Finset Metric Matrix Spin
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {ι : Type*} [Fintype ι] {r : ℝ} {d c x y : V ι} {A B : ι → ι → ℝ}

def jac (d : V ι) (A B : ι → ι → ℝ) (c h : V ι) (i : ι) :=
  (d i + ∑ j, B i j * tau (c j)) * h i +
    ∑ j, (c i * B i j * dt (c j) - A i j * du (c j)) * h j

def ell (A B : ι → ι → ℝ) (c : V ι) (i : ι) :=
  (2+3*|c i|)*(∑ j, |B i j|) + 3 * (∑ j, |A i j|)

lemma component {a b x y v w t s z D r : ℝ}
    (hr : 0 ≤ r) (hw : |w-s| ≤ r)
    (hx : |x-t| ≤ r) (hy : |y-t| ≤ r)
    (hvw : |v-w| ≤ D) (hxy : |x-y| ≤ D) (hz : z = v-w) :
    |b * v * tau x - a * u x - (b * w * tau y - a * u y) -
      (b * tau t * z + (s*b*dt t - a*du t) * (x-y))| ≤
    ((2+3*|s|)*|b| + 3*|a|) * r * D := by
  subst z
  obtain ⟨h1,h2⟩ := scalar hx hy
  have hs : |(v-w)*(tau x-tau t)| ≤ D*r := by
    rw [abs_mul]
    exact mul_le_mul hvw ((lips x t).1.trans hx) (abs_nonneg _) (le_trans (abs_nonneg _) hvw)
  have ht : |(w-s)*(tau x-tau y)| ≤ r*D := by
    rw [abs_mul]
    exact mul_le_mul hw ((lips x y).1.trans hxy) (abs_nonneg _) hr
  have h3 := mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 3*r)
  have h4 := (abs_add _ _).trans (add_le_add hs ht)
  have h5 : |s*(tau x-tau y-dt t*(x-y))| ≤ |s| * (3*r*D) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h1.trans h3) (abs_nonneg _)
  have h6 := (abs_add _ _).trans (add_le_add h4 h5)
  rw [show b * v * tau x - a * u x - (b * w * tau y - a * u y) -
       (b*tau t*(v-w)+(s*b*dt t-a*du t)*(x-y)) =
       b * ((v-w)*(tau x-tau t)+(w-s)*(tau x-tau y)+s*(tau x-tau y-dt t*(x-y)))
         - a*(u x-u y-du t*(x-y)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left h6 (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg _))).trans_eq (by ring)

lemma force_row (d : V ι) (A B : ι → ι → ℝ) (x : V ι) (i : ι) :
    force d A B x i = d i * x i + ∑ j, (B i j * x i * tau (x j) - A i j * u (x j)) := by
  unfold force applyRow u
  rw [sum_sub_distrib,add_mul,sum_mul,← add_sub_assoc]
  congr 2
  exact sum_congr rfl fun j _ => by unfold tau tauR;ring

lemma variation (hr : 0 < r) (d : V ι) (A B : ι → ι → ℝ)
    (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) (i : ι) :
    |force d A B x i - force d A B y i - jac d A B c (x-y) i| ≤ ell A B c i * r * dist x y := by
  have h1 (j : ι) : |x j-c j| ≤ r := by rw [← Real.dist_eq];exact (dist_le_pi_dist x c j).trans hx
  have h2 (j : ι) : |y j-c j| ≤ r := by rw [← Real.dist_eq];exact (dist_le_pi_dist y c j).trans hy
  have hd (j : ι) : |x j-y j| ≤ dist x y := by rw [← Real.dist_eq];exact dist_le_pi_dist x y j
  rw [force_row,force_row,jac,add_mul,add_assoc,sum_mul,← sum_add_distrib,
    add_sub_add_comm,← mul_sub,Pi.sub_apply,add_sub_add_left_eq_sub,← sum_sub_distrib,← sum_sub_distrib]
  unfold ell
  rw [mul_sum,mul_sum,← sum_add_distrib,sum_mul,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
    component hr.le (h2 i) (h1 j) (h2 j) (hd i) (hd j) rfl)

lemma step_lip {R : Matrix ι ι ℝ} {q L : V ι}
    (hr : 0 < r)
    (hq : ∀ h : V ι, ∀ i, |h i - (R *ᵥ jac d A B c h) i| ≤ q i * ‖h‖)
    (hL : ∀ i, (∑ j, |R i j| * ell A B c j) ≤ L i)
    (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) (i : ι) :
    dist (step R (force d A B) x i) (step R (force d A B) y i) ≤
      (q i + L i*r) * dist x y := by
  let e := force d A B x - force d A B y - jac d A B c (x-y)
  have h1 : |(R *ᵥ e) i| ≤ L i * r * dist x y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hL i) hr.le) dist_nonneg)
    change |∑ j, R i j * e j| ≤ _
    rw [sum_mul,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j _
    rw [abs_mul, mul_assoc (|R i j| * ell A B c j) r, mul_assoc |R i j|]
    rw [← mul_assoc (ell A B c j)]
    exact mul_le_mul_of_nonneg_left (variation hr d A B hx hy j) (abs_nonneg _)
  have he : step R (force d A B) x - step R (force d A B) y =
      (x-y - R *ᵥ jac d A B c (x-y)) - R *ᵥ e := by
    dsimp only [e,step]
    rw [Matrix.mulVec_sub,Matrix.mulVec_sub]
    abel
  rw [Real.dist_eq,← Pi.sub_apply,he,Pi.sub_apply,add_mul,dist_eq_norm]
  rw [dist_eq_norm] at h1
  exact (abs_sub _ _).trans (add_le_add (hq _ i) h1)

#print axioms variation
#print axioms step_lip
end
end Gap.Applied