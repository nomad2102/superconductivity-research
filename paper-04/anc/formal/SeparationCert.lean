import SeparationData

/- Integer tests for enclosure traces and endpoint Gram decompositions.
   All coefficients are signed. The common scale is positive. -/
namespace Gap.Separation
set_option autoImplicit false

def grid : ℤ := 10000000

structure Step where
  g : I → ℤ
  lo : I → ℤ
  x : I → ℤ

def zeroBox : Step := ⟨fun _ => 0, fun _ => 0, fun _ => grid⟩

def cost (n m : ℕ) (s : Step) (i : I) :=
  sum8 (fun j => max |a n i j| |a m i j| * s.x j)

def denom (n : ℕ) (s : Step) (i : I) :=
  common * grid * (2 * (i.val : ℤ) + 1) + sum8 (fun j => b n i j * s.lo j)

def StepOK (n m : ℕ) (s t : Step) : Prop :=
  ∀ i, 0 < t.g i ∧ 0 ≤ t.lo i ∧ 0 ≤ t.x i ∧
  grid * cost n m s i ≤ denom n s i * t.g i ∧
  (t.lo i)^2 * (grid^2 + (t.g i)^2) ≤ grid^4 ∧
  (t.g i)^2 * grid^2 ≤ (t.x i)^2 * (grid^2 + (t.g i)^2)

instance (n m : ℕ) (s t : Step) : Decidable (StepOK n m s t) := by
  unfold StepOK
  infer_instance

def chain (n m : ℕ) (s : Step) : List Step → Bool
  | [] => true
  | t :: ts => decide (StepOK n m s t) && chain n m t ts

def M (n : ℕ) (i j : I) := (if i = j then mass n i else 0) - a n i j
def P (n m : ℕ) (i j : I) := M n i j + M m i j

/-- Multiplication by 4 * common² * grid² clears all denominators. -/
def gram (n m e : ℕ) (w : I → ℤ) (i j : I) :=
  2 * common * grid^2 * (M e i j + M e j i) +
  sum8 (fun k => w k * (2 * P n m k i * M e k j + 2 * M e k i * P n m k j -
    P n m k i * P n m k j))

def remainder (n m e : ℕ) (w : I → ℤ) (R : I → I → ℤ) (i j : I) :=
  gram n m e w i j - sum8 (fun k => R k i * R k j)

def StrictRows (Y : I → I → ℤ) : Prop :=
  ∀ i, sum8 (fun j => |Y i j|) < 2 * Y i i

instance (Y : I → I → ℤ) : Decidable (StrictRows Y) := by
  unfold StrictRows
  infer_instance

def WeightOK (m : ℕ) (g w : I → ℤ) : Prop :=
  ∀ i, 0 < w i ∧ 0 < g i ∧ w i * mass m i * (g i)^2 ≤ common * grid^4

instance (m : ℕ) (g w : I → ℤ) : Decidable (WeightOK m g w) := by
  unfold WeightOK
  infer_instance

def row (x : List ℤ) (i : I) := x.getD i.val 0
def matrix (x : List (List ℤ)) (i : I) := row (x.getD i.val [])

end Gap.Separation
