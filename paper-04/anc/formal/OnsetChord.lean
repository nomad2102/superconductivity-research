import Einstein
import Gap
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Continuity

/- Polynomial variables near the normalized branch. The last scalar
   coordinate q is the square of the head amplitude. -/
namespace Onset.Branch
open Matrix Finset Gap
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

abbrev State := (Fin 8 → ℝ) × (Fin 8 → ℝ) × ℝ
abbrev Coord := Option (Fin 8 ⊕ Fin 8)

def pack (s : State) : Coord → ℝ
  | none => s.2.2
  | some (.inl i) => s.1 i
  | some (.inr i) => s.2.1 i

def unpack (f : Coord → ℝ) : State :=
  (fun i => f (some (.inl i)), fun i => f (some (.inr i)), f none)

theorem pack_unpack (f : Coord → ℝ) : pack (unpack f) = f := by
  funext j
  rcases j with _ | (i|i) <;> rfl

theorem pack_injective : Function.Injective pack := by
  intro a b h
  exact congrArg unpack h

theorem pack_zero : pack 0 = 0 := by
  funext j
  rcases j with _ | (i|i) <;> rfl

def G (l : ℝ) (s : State) : State :=
  (fun i => (eisD i + applyRow (eisB l) s.2.1 i) * s.1 i -
    applyRow (eisA l) (fun j => s.2.1 j * s.1 j) i,
   fun i => (s.2.1 i)^2 * (1 + s.2.2*(s.1 i)^2) - 1,
   s.1 0 - 1)

theorem G_zero_iff (l : ℝ) (v t : Fin 8 → ℝ) (q : ℝ) :
    G l (v,t,q) = 0 ↔
    (∀ i, (eisD i + applyRow (eisB l) t i) * v i =
      applyRow (eisA l) (fun j => t j * v j) i) ∧
    (∀ i, (t i)^2 * (1 + q*(v i)^2) = 1) ∧ v 0 = 1 := by
  constructor
  · intro h
    exact ⟨fun i => sub_eq_zero.mp (congrFun (congrArg Prod.fst h) i),
      fun i => sub_eq_zero.mp (congrFun (congrArg (fun s : State => s.2.1) h) i),
      sub_eq_zero.mp (congrArg (fun s : State => s.2.2) h)⟩
  · rintro ⟨h,ht,h0⟩
    exact Prod.ext (funext (fun i => sub_eq_zero.mpr (h i)))
      (Prod.ext (funext (fun i => sub_eq_zero.mpr (ht i))) (sub_eq_zero.mpr h0))

def J (l : ℝ) (a b : State) : Matrix Coord Coord ℝ :=
  Matrix.of fun r c => match r, c with
  | none, some (.inl j) => if j = 0 then 1 else 0
  | none, _ => 0
  | some (.inl _), none => 0
  | some (.inl i), some (.inl j) =>
    (if i = j then eisD i + applyRow (eisB l) a.2.1 i else 0) - eisA l i j * a.2.1 j
  | some (.inl i), some (.inr j) => b.1 i * eisB l i j - eisA l i j * b.1 j
  | some (.inr i), none => (a.2.1 i)^2 * (b.1 i)^2
  | some (.inr i), some (.inl j) =>
    if i = j then (a.2.1 i)^2 * a.2.2 * (a.1 i + b.1 i) else 0
  | some (.inr i), some (.inr j) =>
    if i = j then (a.2.1 i + b.2.1 i) * (1 + b.2.2 * (b.1 i)^2) else 0

def action (l : ℝ) (a b d : State) : State :=
  (fun i => (eisD i + applyRow (eisB l) a.2.1 i) * d.1 i +
    b.1 i * applyRow (eisB l) d.2.1 i -
    applyRow (eisA l) (fun j => a.2.1 j * d.1 j + b.1 j * d.2.1 j) i,
   fun i => (a.2.1 i)^2 * (b.1 i)^2 * d.2.2 +
     (a.2.1 i)^2 * a.2.2 * (a.1 i + b.1 i) * d.1 i +
     (a.2.1 i + b.2.1 i) * (1 + b.2.2 * (b.1 i)^2) * d.2.1 i,
   d.1 0)

theorem J_action (l : ℝ) (a b d : State) :
    J l a b *ᵥ pack d = pack (action l a b d) := by
  funext k
  rw [mulVec, dotProduct, Fintype.sum_option, Fintype.sum_sum_type]
  rcases k with _ | (i|i)
  · simp [pack,J,action,ite_mul]
  · simp only [pack,J,action,of_apply,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
      sum_ite_eq,mem_univ,if_true,zero_add,applyRow]
    simp only [mul_add, sum_add_distrib, mul_sum, mul_assoc]
    ring
  · simp [pack,J,action,ite_mul,add_assoc]

theorem chord_action (l : ℝ) (a b : State) :
    J l a b *ᵥ pack (a-b) = pack (G l a - G l b) := by
  rw [J_action]
  apply congrArg pack
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp only [action, G, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, applyRow]
    have ht (j : Fin 8) :
        a.2.1 j * (a.1 j - b.1 j) + b.1 j * (a.2.1 j - b.2.1 j) =
        a.2.1 j * a.1 j - b.2.1 j * b.1 j := by ring
    simp_rw [ht, mul_sub, sum_sub_distrib]
    ring
  · funext i
    simp only [action, G, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    ring
  · simp only [action, G, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    ring

theorem continuous_J :
    Continuous (fun p : ℝ × State × State => J p.1 p.2.1 p.2.2) := by
  let Q := ℝ × State × State
  have va (i : Fin 8) : Continuous (fun p : Q => p.2.1.1 i) :=
    (continuous_apply i).comp continuous_snd.fst.fst
  have vb (i : Fin 8) : Continuous (fun p : Q => p.2.2.1 i) :=
    (continuous_apply i).comp continuous_snd.snd.fst
  have ta (i : Fin 8) : Continuous (fun p : Q => p.2.1.2.1 i) :=
    (continuous_apply i).comp continuous_snd.fst.snd.fst
  have tb (i : Fin 8) : Continuous (fun p : Q => p.2.2.2.1 i) :=
    (continuous_apply i).comp continuous_snd.snd.snd.fst
  have qa : Continuous (fun p : Q => p.2.1.2.2) := continuous_snd.fst.snd.snd
  have qb : Continuous (fun p : Q => p.2.2.2.2) := continuous_snd.snd.snd.snd
  have lag (k : ℕ) : Continuous (fun p : Q => eisLag p.1 k) := by
    unfold eisLag
    exact (continuous_const.mul continuous_fst).div_const _
  have ca (i j : Fin 8) : Continuous (fun p : Q => eisA p.1 i j) :=
    ((lag (i.val-j.val+(j.val-i.val))).add (lag (i.val+j.val+1))).sub continuous_const
  have cb (i j : Fin 8) : Continuous (fun p : Q => eisB p.1 i j) :=
    (lag (i.val-j.val+(j.val-i.val))).sub (lag (i.val+j.val+1))
  have d (i : Fin 8) : Continuous (fun p : Q =>
      eisD i + applyRow (eisB p.1) p.2.1.2.1 i) :=
    continuous_const.add (continuous_finset_sum _ fun j _ => (cb i j).mul (ta j))
  apply continuous_matrix
  intro i j
  rcases i with _ | (i|i) <;> rcases j with _ | (j|j)
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · simp only [J,of_apply]
    apply Continuous.sub
    · split_ifs
      · exact d i
      · exact continuous_const
    · exact (ca i j).mul (ta j)
  · exact ((vb i).mul (cb i j)).sub ((ca i j).mul (vb j))
  · exact ((ta i).pow 2).mul ((vb i).pow 2)
  · simp only [J,of_apply]
    split_ifs
    · exact (((ta i).pow 2).mul qa).mul ((va i).add (vb i))
    · exact continuous_const
  · simp only [J,of_apply]
    split_ifs
    · exact ((ta i).add (tb i)).mul (continuous_const.add (qb.mul ((vb i).pow 2)))
    · exact continuous_const

#print axioms G_zero_iff
#print axioms J_action
#print axioms chord_action
#print axioms continuous_J
end
end Onset.Branch
