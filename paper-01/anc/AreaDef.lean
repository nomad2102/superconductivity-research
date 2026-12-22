import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- Transfers are indexed by the actual shift j ≥ 1. No value of f 0 is used.
   Write z i = sqrt (p i) * y i, so y is the unnormalized coordinate. -/
namespace Area
open Finset
noncomputable section
set_option autoImplicit false

def p (i : ℕ) : ℝ := 2 * (i : ℝ) + 1
def d (w : ℕ → ℝ) (i : ℕ) : ℝ := w i / p i

def back (i j : ℕ) : ℕ := if j ≤ i then i - j else j - i - 1

def coef (w : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (d w (i+j) + d w (back i j) - (if j ≤ i then 2 * d w i else 0)) / w i

def row (f w : ℕ → ℝ) (i J : ℕ) : ℝ :=
  ∑ k ∈ range J, f (k+1) * coef w i (k+1)

def entry (f : ℕ → ℝ) (i m : ℕ) : ℝ :=
  (if i < m then f (m-i) else if m < i then f (i-m) else 0) + f (i+m+1)

def loss (f : ℕ → ℝ) (i : ℕ) : ℝ := 2 * ∑ k ∈ range i, f (k+1)

def form (f : ℕ → ℝ) (n : ℕ) (y : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range n, ∑ m ∈ range n, entry f i m * y i * y m) -
    ∑ i ∈ range n, loss f i * y i ^ 2

def energy (n : ℕ) (y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range n, p i * y i ^ 2

end
end Area
