import AreaDef

/- Integer-only checker. All numerators, including the bonuses for the omitted
   positive terms, are compared by cross multiplication with natural numbers. -/
namespace Area
set_option autoImplicit false

def scale : ℕ := 1073741824000000000
def grid : ℕ := 32768

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f (n+1)

def through (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | n+1 => through f n && f (n+1)

def pp (i : ℕ) := 2*i+1
def down (a b : ℕ) := (scale*a)/b
def up (a b : ℕ) := down a b + 1
def denom (B C j : ℕ) := B + C * j^2
def gain (A B C : ℕ) (w : ℕ → ℕ) (i j : ℕ) :=
  up A (denom B C j) * (up (w (i+j)) (pp (i+j)) + up (w (back i j)) (pp (back i j)))
def cost (A B C : ℕ) (w : ℕ → ℕ) (i j : ℕ) :=
  if j ≤ i then down A (denom B C j) * (2 * down (w i) (pp i)) else 0

def remDen (N C : ℕ) := C * (3 * (2*N)^2)

def convexOK (w : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (2*w i*pp (i-1)*pp (i+1) ≤ (w (i-1)*pp (i+1)+w (i+1)*pp (i-1))*pp i)

def headOK (N A B C K : ℕ) (w : ℕ → ℕ) (i : ℕ) : Bool :=
  decide (w N ≤ w i) && (decide (i = 0) || convexOK w i) &&
  decide (sumN (gain A B C w i) (3*N) * remDen N C + scale^2*w N*(2*A) ≤
    (sumN (cost A B C w i) (3*N) + scale*K*w i) * remDen N C)

structure Witness where
  N : ℕ
  weights : List ℕ
  K : ℕ

def Witness.w (v : Witness) (i : ℕ) := v.weights.getD (min i v.N) 0

def valid (v : Witness) (A B C : ℕ) : Bool :=
  decide (0 < v.N) && decide (0 < v.w v.N) && decide (0 < C) &&
  through (headOK v.N A B C v.K v.w) v.N

def atGrid (v : Witness) (X : ℕ) : Bool := valid v (X*grid) (X^2) (grid^2)
def capInt : ℕ := 725293212 * grid^2
def linkOK (X Y : ℕ) (v t : Witness) : Bool :=
  decide (X < Y) && decide (max v.K t.K + 4000000000*(Y-X)^2 ≤ capInt)

inductive Cover where
  | leaf (X Y : ℕ) (v t : Witness)
  | join (m : ℕ) (l r : Cover)

def Cover.ok : Cover → ℕ → ℕ → Bool
  | .leaf a b v t, x, y =>
    decide (a = x) && decide (b = y) && atGrid v a && atGrid t b && linkOK a b v t
  | .join m l r, x, y => l.ok x m && r.ok m y

end Area
