import Lean.Elab.Command

/- The exported certificate has one record per row. Fixed-width fields are
   little-endian in each natural number. Kernels are stored independently, as
   one stream L(0), ..., L(2N−1), C per ordered pair of bands. -/
namespace Gap.Panel
set_option autoImplicit false

def S : Nat := 1000000000000
def P : Nat := 1000000000000000

def names : List String := ["AlV3", "CRu3Ta", "Ga", "Nb", "Nb3Sn", "NbSe2",
  "Pb", "Ru", "RuSbZr", "Sn", "V", "CaC6-figure", "CaC6-E10",
  "CaC6-E50", "CaC6-E170"]

def temperatures : List Nat := [2,4,8,16,32,64,128]

def grid : List (Nat × Nat × Nat) :=
  (List.range names.length).bind fun k =>
    [32,64].bind fun n => temperatures.map fun t => (k,t,n)

def bits (o w x : Nat) : Nat := (x >>> o) &&& ((1 <<< w) - 1)

namespace Signed
def column := bits 0 64
def weightedDiag := bits 64 64
def balanceLoss := bits 128 32
def twiceDiag := bits 160 128
def absSum := bits 288 128
def marginLoss := bits 416 96

def valid (p r : Nat) : Bool :=
  decide (column r + p * balanceLoss r ≤ weightedDiag r) &&
  decide (absSum r + p * marginLoss r < twiceDiag r)
end Signed

namespace Clip
def weight := bits 0 64
def cost := bits 64 320
def cap := bits 384 320
def loss := bits 704 288
def valid (p r : Nat) : Bool :=
  decide (0 < weight r) && decide (cost r + p * loss r < cap r)
end Clip

namespace Root
def sign := bits 0 1
def V := bits 1 63
def X (r : Nat) : Int := if sign r = 0 then (V r : Int) else -(V r : Int)
def T := bits 64 64
def H := bits 128 224
def Q := bits 352 256
def U := bits 608 192
def lhs (D r : Nat) := D^2 * P * H r + D * Q r + P^2 * U r
def rhs (D : Nat) := D * S * P^4

def valid (D maxX maxL r : Nat) : Bool :=
  decide ((T r)^2 * (P^2 + (V r)^2) ≤ P^4) &&
  decide (P^4 < (T r + 1)^2 * (P^2 + (V r)^2)) &&
  decide (V r ≤ maxX) && decide (lhs D r ≤ maxL)
end Root

inductive Cert where
  | zero (p : Nat) (rows : List Nat) (q : Nat) (clips : List Nat)
  | root (D maxX maxL : Nat) (rows : List Nat)

def Cert.units : Cert → Nat
  | .zero p _ q _ => max p q
  | .root .. => 1

def Cert.valid (m : Nat) : Cert → Bool
  | .zero p rows q clips =>
    decide (0 < p) && decide (rows.length = m) && rows.all (Signed.valid p) &&
    decide (clips.length = if q = 0 then 0 else m) && clips.all (Clip.valid q)
  | .root D maxX maxL rows =>
    decide (10000000 ≤ D) && decide (rows.length = m) &&
    decide (P < D * maxX) && decide (maxL < Root.rhs D) &&
    rows.any (fun r => decide (Root.V r = maxX)) &&
    rows.any (fun r => decide (Root.lhs D r = maxL)) &&
    rows.all (Root.valid D maxX maxL)

structure Case where
  model : Nat
  temp : Nat
  cutoff : Nat
  blocks : List Nat
  cert : Cert

def Case.key (c : Case) := (c.model,c.temp,c.cutoff)
def Case.bands (c : Case) := if c.model < 11 then 1 else 3
def Case.dim (c : Case) := c.cutoff * c.bands
def Case.zero (c : Case) : Bool := match c.cert with
  | .zero .. => true
  | .root .. => false
def Case.clipped (c : Case) : Bool := match c.cert with
  | .zero _ _ q _ => decide (0 < q)
  | .root .. => false

def entry (x k : Nat) := bits (48*k) 48 x
def Case.block (c : Case) (i j : Nat) :=
  c.blocks.getD (i % c.bands * c.bands + j % c.bands) 0
def Case.freq (c : Case) (i : Nat) := i / c.bands
def Case.near (c : Case) (i j : Nat) :=
  (c.freq i - c.freq j) + (c.freq j - c.freq i)
def Case.far (c : Case) (i j : Nat) := c.freq i + c.freq j + 1
def Case.d (c : Case) (i : Nat) := 2 * c.freq i + 1
def Case.A (c : Case) (i j : Nat) : Int :=
  (entry (c.block i j) (c.near i j) : Int) + entry (c.block i j) (c.far i j) -
  entry (c.block i j) (2*c.cutoff)
def Case.B (c : Case) (i j : Nat) : Int :=
  (entry (c.block i j) (c.near i j) : Int) - entry (c.block i j) (c.far i j)

/-- The near lag is below N. Its next step must pay for both perturbed lags. -/
def drops (n p x : Nat) : Nat → Bool
  | 0 => true
  | k+1 => drops n p x k &&
    decide (entry x (k+1) + (if k < n then 2*p else 0) ≤ entry x k)

def Case.valid (c : Case) : Bool :=
  decide (0 < c.cutoff) && decide (c.blocks.length = c.bands * c.bands) &&
  c.blocks.all (fun x => drops c.cutoff c.cert.units x (2*c.cutoff - 1)) &&
  c.cert.valid c.dim

def totals (cs : List Case) : Nat × Nat × Nat × Nat :=
  (cs.length, (cs.filter Case.zero).length, (cs.filter (fun c => !c.zero)).length,
   (cs.filter Case.clipped).length)

/- This command gives the kernel the term Eq.refl true for a closed Boolean
   check. It avoids reducing the same large expression in the elaborator.
   A false check is rejected by ordinary declaration type checking. -/
open Lean Elab Command in
elab "panel_refl " n:ident " : " c:ident : command => do
  let ns ← getCurrNamespace
  let test := mkConst (ns ++ c.getId)
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) test (mkConst ``Bool.true)
  let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  liftCoreM <| Lean.addDecl (.thmDecl {
    name := ns ++ n.getId, levelParams := [], type := ty, value := pf })

end Gap.Panel

