import PanelNumbers

/- Exact executable replay. Keep this separate from the proof audit.
   The inputs are the very same packed integers as in the checked Case
   declarations, plus the full archived congruences and preconditioners. -/
namespace Gap.Panel.Replay
set_option autoImplicit false

abbrev Vec := Array Int
abbrev Mat := Array Vec
def ab (a : Int) : Int := a.natAbs
def vec (n : Nat) (f : Nat → Int) : Vec := ((List.range n).map f).toArray
def mat (n : Nat) (f : Nat → Nat → Int) : Mat :=
  ((List.range n).map (fun i => vec n (f i))).toArray
def sum (x : Vec) : Int := x.foldl (· + ·) 0
def tr (A : Mat) := mat A.size fun i j => A[j]![i]!
def dot (x y : Vec) : Int := Id.run do
  let mut acc := 0
  for j in [:x.size] do
    acc := acc + x[j]! * y[j]!
  return acc
def prod (A B : Mat) : Mat :=
  let D := tr B
  mat A.size fun i j => dot A[i]! D[j]!

def need (test : Bool) (msg : String) : IO Unit := do
  unless test do throw (IO.userError msg)

def signed (c : Case) (A B R : Mat) (d : Vec) (data clips : Array Nat) : IO Unit := do
  let m := c.dim
  let w := vec m fun i => if c.bands == 1 then 1 else #[412,104,249][i % 3]!
  let D := vec m fun i => S * d[i]! + sum B[i]!
  let V := mat m fun i j => w[i]! * ((if i == j then D[i]! else 0) - A[i]![j]!)
  let Q := mat m fun i j => V[i]![j]! + V[j]![i]!
  let RT := tr R
  let Y := prod RT (prod Q R)
  let u := vec m fun i => sum (R[i]!.map ab)
  let sw := sum w
  let su := sum u
  let swu := dot w u
  let loss := vec m fun i => 4 * (m:Int) * w[i]! * u[i]! + 3 * (w[i]! * su + swu)
  let BT := tr B
  for i in [:m] do
    let r := data[i]!
    need (dot BT[i]! w == Signed.column r && w[i]! * D[i]! == Signed.weightedDiag r &&
      2 * ((m:Int)*w[i]! + sw) == Signed.balanceLoss r &&
      2 * Y[i]![i]! == Signed.twiceDiag r && sum (Y[i]!.map ab) == Signed.absSum r &&
      dot (RT[i]!.map ab) loss == Signed.marginLoss r) s!"signed row {i}"
    need (R[i]![i]! != 0) "triangular diagonal"
    for j in [:i] do need (R[i]![j]! == 0 && Y[i]![j]! == Y[j]![i]!) "congruence"
  if clips.isEmpty then return
  let v := vec m fun i => Clip.weight clips[i]!
  let den0 : Nat := d.foldl (fun z a => Nat.lcm z a.natAbs) (1 : Nat)
  let L : Int := den0
  for i in [:m] do
    let r := clips[i]!
    let mut cost : Int := 0
    let mut err : Int := 0
    for j in [:m] do
      let x := d[i]! * v[j]!
      let y := v[i]! * d[j]!
      let den := L / d[j]!
      cost := cost + max (ab A[i]![j]! * x - B[i]![j]! * y) 0 * den
      err := err + (3*x + 2*y)*den
    need (cost == Clip.cost r && err == Clip.loss r && (S:Int)*L*v[i]!*d[i]! == Clip.cap r)
      s!"clipped row {i}"

def root (c : Case) (A B Y : Mat) (d : Vec) (data : Array Nat) : IO Unit := do
  let m := c.dim
  let n : Int := m
  let p : Int := P
  let s : Int := S
  let x := data.map Root.X
  let T := vec m fun i => Root.T data[i]!
  let v := x.map ab
  let tx := vec m fun i => T[i]! * x[i]!
  let am := vec m fun i => sum (A[i]!.map ab)
  let bm := B.map sum
  let z := vec m fun i => s*p*d[i]! + dot B[i]! T
  let f := vec m fun i => x[i]! * z[i]! - dot A[i]! tx
  let e := vec m fun i => v[i]!*bm[i]! + dot (A[i]!.map ab) v + n*(2*v[i]! + 3*p)*p
  let K := mat m fun i j =>
    ((if i == j then z[i]!*p^4 else 0) - (A[i]![j]!*p^2 + x[i]!*B[i]![j]!*x[j]!)*T[j]!^3)
      / (s*p^4)
  let E := vec m fun i => bm[i]!*p^2 + 3*(v[i]!*dot B[i]! v + am[i]!*p^2) +
    n*s*p^2 + n*(5*p + 2*v[i]!)*p^2
  let L := vec m fun i => (2*p + 3*v[i]!)*(bm[i]! + 2*n) + 3*p*(am[i]! + 3*n)
  let YK := prod Y K
  for i in [:m] do
    let r := data[i]!
    let y := Y[i]!.map ab
    let H := ab (dot Y[i]! f) + dot y e
    let G := sum (vec m fun j => ab ((if i == j then p^2 else 0) - YK[i]![j]!))
    let Q := G*s*p^2 + dot y E
    let U := dot y L
    need (H == Root.H r && Q == Root.Q r && U == Root.U r) s!"nonzero row {i}"

def readLine (file : IO.FS.Handle) : IO String := do return (← file.getLine).trim
def nats (file : IO.FS.Handle) : IO (List Nat) := do
  let t ← readLine file
  if t.isEmpty then return []
  return (t.splitOn " ").map String.toNat!
def matrix (file : IO.FS.Handle) (m : Nat) : IO Mat := do
  let mut a := #[]
  for _ in [:m] do
    let row := ((← readLine file).splitOn " ").map String.toInt!
    need (row.length == m) "matrix dimension"
    a := a.push row.toArray
  return a

def run (file : IO.FS.Handle) : IO Unit := do
  let mut count := 0
  let mut nz := 0
  let mut clipped := 0
  for key in grid do
    let [model, temp, cutoff, tag, p, q, h] ← nats file | throw (IO.userError "header")
    let blocks ← nats file
    let rows ← nats file
    let clips ← nats file
    let cert := if tag == 0 then Cert.zero p rows q clips else Cert.root p q h rows
    let c : Case := ⟨model,temp,cutoff,blocks,cert⟩
    need (c.key == key && c.valid) s!"record {count}"
    let m := c.dim
    let Y ← matrix file m
    let A := mat m c.A
    let B := mat m c.B
    let d := vec m fun i => c.d i
    if c.zero then
      signed c A B Y d rows.toArray clips.toArray
      if c.clipped then clipped := clipped + 1
    else
      root c A B Y d rows.toArray
      nz := nz + 1
    count := count + 1
    if count % 14 == 0 then IO.println s!"{count}/210 dense products matched"
  need ((← file.getLine).isEmpty && count == 210 && nz == 100 && clipped == 90) "total"
  IO.println "All 110 signed, 90 clipped and 100 local contraction certificates matched."
end Gap.Panel.Replay

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "supply a replay data file")
  IO.FS.withFile path .read Gap.Panel.Replay.run