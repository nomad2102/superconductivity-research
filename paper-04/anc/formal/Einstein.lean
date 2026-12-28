import Mathlib.Data.Real.Basic

/- The one-band, eight-frequency example in Theorem 1. Both the pairing and
   normal sums use exactly the eight positive indices. -/
namespace Gap
noncomputable section

def eisD (i : Fin 8) : ℝ := 2 * (i.val : ℝ) + 1

def eisLag (l : ℝ) (k : ℕ) : ℝ := 4 * l / (4 + (k : ℝ)^2)

def eisA (l : ℝ) (i j : Fin 8) : ℝ :=
  eisLag l (i.val - j.val + (j.val - i.val)) + eisLag l (i.val + j.val + 1)
    - if j.val < 2 then 2 / 5 else 0

def eisB (l : ℝ) (i j : Fin 8) : ℝ :=
  eisLag l (i.val - j.val + (j.val - i.val)) - eisLag l (i.val + j.val + 1)

end
end Gap
