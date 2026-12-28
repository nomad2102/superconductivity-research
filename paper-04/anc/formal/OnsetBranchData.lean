import OnsetIntervals
import OnsetData

/- Integer intervals for the two null vectors and for the slope
   and cubic coefficient. The zeroth entry is exact. -/
namespace Onset.Branch
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def T : ℤ := 10000000000
def U : ℤ := T * (scale : ℤ)
def V : ℤ := 100000000
def coupling : Box := (11562336601, 11562336602)

def X (i : ℕ) : ℤ :=
  [V,26580026,10282458,3747359,764129,-667206,-1360893,-1686253].getD i 0
def Z (i : ℕ) : ℤ :=
  [V,27258666,19235194,10923623,6697892,4335494,2929936,2044028].getD i 0
def R (i : ℕ) : ℤ := [100,38,15,6,3,3,3,3].getD i 0
def P (i : ℕ) : ℤ := [100,34,24,14,9,6,4,3].getD i 0

def band (a w : ℕ → ℤ) (j : ℕ) : Box :=
  if j = 0 then fixed (a j) else (a j - w j, a j + w j)

def M (i j : ℕ) : Box :=
  plus (fixed (T * base i j)) (times coupling (fixed (slope i j)))

def B (i j : ℕ) : Box := times coupling (fixed (near i j - far i j))
def D (i : ℕ) : Box := plus (fixed (U * (2 * i + 1))) (total (B i))

def face (w : ℕ → ℤ) (i j : ℕ) : Box :=
  if j = 0 then fixed 0 else if i = j then fixed (w i) else (-w j,w j)

def row (m : ℕ → ℕ → Box) (a w : ℕ → ℤ) (i : ℕ) : Box :=
  plus (total (fun j => times (m i j) (face w i j)))
    (times (-1,1) (total (fun j => times (m i j) (fixed (a j)))))

def slopeBox : Box := total fun i => total fun j =>
  times (times (band Z P i) (fixed (slope i j))) (band X R j)

def cubicBox : Box := total fun i =>
  times (times (band Z P i) (band X R i))
    (minus (times (times (D i) (band X R i)) (band X R i))
      (total (fun j => times (times (B i j) (band X R j)) (band X R j))))

def slopeDen : ℤ := (scale : ℤ) * V^2
def cubicDen : ℤ := 2 * U * V^4

theorem right_faces : ∀ i : Fin 8, i.val ≠ 0 → 0 < (row M X R i).1 := by decide
theorem left_faces : ∀ i : Fin 8, i.val ≠ 0 → 0 < (row (fun j k => M k j) Z P i).1 := by decide

theorem signs : ∀ i : Fin 8,
    (i.val < 5 → 0 < (band X R i).1) ∧ (5 ≤ i.val → (band X R i).2 < 0) := by decide

theorem slope_bounds :
    -191489473 * slopeDen ≤ slopeBox.1 * V ∧ slopeBox.2 * V ≤ -191489021 * slopeDen := by decide

theorem cubic_bounds :
    91270387 * cubicDen ≤ cubicBox.1 * V ∧ cubicBox.2 * V ≤ 91270408 * cubicDen := by decide

#print axioms right_faces
#print axioms left_faces
#print axioms signs
#print axioms slope_bounds
#print axioms cubic_bounds
end Onset.Branch
