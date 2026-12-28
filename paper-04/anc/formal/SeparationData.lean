import Einstein
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Gap.Separation
open Finset
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

abbrev I := Fin 8

def q (i : I) : ℤ := [70205,18690,7271,2707,641,0,0,0].getD i.val 0

def v (i : I) : ℤ :=
  [100000000,26624049,10354513,3837277,863548,1007000,1480000,1700000].getD i.val 0

def test (i j : I) : ℤ :=
  if 5 ≤ i.val ∧ j.val < (if i.val = 7 then 3 else 2) then -v j else v j

def floorEntry (i k : I) : ℤ :=
  (([[80563035,14094097,4684982,1124517,206344,-30820,-86075,-94325],
     [19026178,5117405,2089200,508929,89663,-12852,-34763,-37203],
     [6056112,2291551,1566834,473209,83413,-11270,-28769,-29410],
     [1636615,792407,963334,439579,96770,-13077,-31334,-30070],
     [-84780,136854,515514,293781,98739,-16773,-40303,-36308],
     [714092,112660,-168935,-34768,61886,129851,122040,81394],
     [1019391,215715,-103003,-19899,35517,94126,136548,115376],
     [1304426,320151,-103131,-40371,-724,36761,84153,118802]] : List (List ℤ)).getD i.val []).getD k.val 0

def sum8 (f : I → ℤ) : ℤ :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7))))))

def den : ℕ := 497908397233000
def common : ℤ := den * (50000 : ℤ)
def lag (n k : ℕ) : ℤ := Int.ofNat (4 * n * (den / (4 + k^2)))
def a (n : ℕ) (i j : I) : ℤ :=
  lag n (i.val - j.val + (j.val - i.val)) + lag n (i.val + j.val + 1)
    - if j.val < 2 then (den : ℤ) * 20000 else 0
def b (n : ℕ) (i j : I) : ℤ :=
  lag n (i.val - j.val + (j.val - i.val)) - lag n (i.val + j.val + 1)
def mass (n : ℕ) (i : I) : ℤ :=
  common * (2 * (i.val : ℤ) + 1) + sum8 (b n i)
def mulRow (n : ℕ) (x : I → ℤ) (i : I) : ℤ := sum8 (fun j => a n i j * x j)
def diff (n m : ℕ) (i k : I) : ℤ :=
  a n i k * mulRow m (test i) k - floorEntry i k * mass n i * mass m k

def left : ℕ := 57500
def right : ℕ := 57811

theorem supportQ : ∀ i, 0 ≤ q i ∧ (0 < q i →
    (mass left i * q i + 98 * common < mulRow left q i) ∧
    (mass right i * q i + 98 * common < mulRow right q i)) := by decide

theorem supportV : ∀ i, 0 < v i ∧ 1002 * v i < 1000 * sum8 (floorEntry i) := by decide

theorem mixed : ∀ i k, 0 ≤ diff left left i k ∧ 0 ≤ diff right right i k ∧
    0 ≤ diff left right i k + diff right left i k := by decide

lemma sum8_cast (f : I → ℤ) :
    (sum8 f : ℝ) = ∑ i, (f i : ℝ) := by
  unfold sum8 I
  push_cast
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rfl

#print axioms mixed
end Gap.Separation
