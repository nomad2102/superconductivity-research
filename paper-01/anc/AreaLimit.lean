import AreaError
import Mathlib.Topology.Instances.Real
import Mathlib.Topology.Order.MonotoneConvergence

/- Convergence of the signed form for every vector of finite weighted energy.
   Add a nonnegative majorant to the form, take two increasing limits, then
   subtract. This works for arbitrary signs of the transfers and coordinates. -/
namespace Area
open Finset Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

private lemma loss_upper {g : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hg : ∀ j, 0 < j → g j ≤ D / (j:ℝ)^2) (i : ℕ) : loss g i ≤ 4*D := by
  have h : (∑ k ∈ range i, g (k+1)) + 2*D/((i:ℝ)+1) ≤ 2*D := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : 2*D/((i:ℝ)+1) - 2*D/((i:ℝ)+1+1) - D/((i:ℝ)+1)^2 =
          D*i / (((i:ℝ)+1)^2*((i:ℝ)+1+1)) := by
        field_simp
        ring
      have hstep : D/((i:ℝ)+1)^2 ≤ 2*D/((i:ℝ)+1) - 2*D/((i:ℝ)+1+1) := by
        rw [← sub_nonneg, e]
        positivity
      have hi := hg (i+1) (by omega)
      rw [sum_range_succ, Nat.cast_succ]
      push_cast at hi
      linarith only [ih, hi, hstep]
  unfold loss
  linarith only [h, show 0 ≤ 2*D/((i:ℝ)+1) by positivity]

private def accum (a : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range n, ∑ j ∈ range n, a i j) + ∑ i ∈ range n, b i

private lemma accum_mono {a : ℕ → ℕ → ℝ} {b : ℕ → ℝ}
    (ha : ∀ i j, 0 ≤ a i j) (hb : ∀ i, 0 ≤ b i) : Monotone (accum a b) := by
  intro n m h
  apply add_le_add _ (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => hb i))
  calc
    (∑ i ∈ range n, ∑ j ∈ range n, a i j) ≤ ∑ i ∈ range n, ∑ j ∈ range m, a i j :=
      sum_le_sum fun i _ =>
        sum_le_sum_of_subset_of_nonneg (range_mono h) (fun j _ _ => ha i j)
    _ ≤ ∑ i ∈ range m, ∑ j ∈ range m, a i j :=
      sum_le_sum_of_subset_of_nonneg (range_mono h) fun i _ _ =>
        sum_nonneg (fun j _ => ha i j)

private lemma majorant_bound {g : ℕ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hg : ∀ j, 0 ≤ g j) (hcap : ∀ j, 0 < j → g j ≤ D / (j:ℝ)^2)
    (z : ℕ → ℝ) (n : ℕ) :
    accum (fun i j => entry g i j * z i * z j) (fun i => loss g i * z i ^ 2) n ≤
      16*D * energy n z := by
  have hform := form_error (f := g) hD
    (fun j hj => by rw [abs_of_nonneg (hg j)]; exact hcap j hj) n z
  have hloss : (∑ i ∈ range n, loss g i * z i ^ 2) ≤ 4*D * energy n z := by
    rw [energy, mul_sum]
    refine sum_le_sum ?_
    intro i _
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hp : 1 ≤ p i := by unfold p; linarith [Nat.cast_nonneg (α := ℝ) i]
    exact (loss_upper hD hcap i).trans (le_mul_of_one_le_right (by positivity) hp)
  unfold form at hform
  unfold accum
  linarith only [hloss, hform]

private lemma increasing_limit {a : ℕ → ℝ} {C : ℝ} (ha : Monotone a) (hc : ∀ n, a n ≤ C) :
    ∃ L : ℝ, Tendsto a atTop (𝓝 L) := by
  have hb : BddAbove (Set.range a) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hc n
  exact ⟨_, tendsto_atTop_ciSup ha hb⟩

theorem form_limit {f y : ℕ → ℝ} {D E : ℝ} (hD : 0 ≤ D)
    (hf : ∀ j, 0 < j → |f j| ≤ D / (j:ℝ)^2)
    (hy : Tendsto (fun n => energy n y) atTop (𝓝 E)) :
    ∃ V : ℝ, Tendsto (fun n => form f n y) atTop (𝓝 V) := by
  let g := fun i => |f i|
  let z := fun i => |y i|
  let a := fun i j => entry g i j * z i * z j
  let b := fun i => loss g i * z i ^ 2
  let M := accum a b
  have henergy : Monotone (fun n => energy n y) := by
    intro n m h
    unfold energy p
    exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => by positivity)
  have hE (n : ℕ) : energy n y ≤ E := henergy.ge_of_tendsto hy n
  have hM (n : ℕ) : M n ≤ 16*D * E := by
    apply le_trans (majorant_bound (g := g) hD (fun _ => abs_nonneg _) hf z n)
    have hz : energy n z = energy n y := by simp only [energy, z, sq_abs]
    rw [hz]
    exact mul_le_mul_of_nonneg_left (hE n) (by positivity)
  have hentry (i j : ℕ) : |entry f i j| ≤ entry g i j := by
    simp only [entry, g]
    split_ifs <;> first | exact abs_add_le _ _ | simp
  have ha (i j : ℕ) : |entry f i j * y i * y j| ≤ a i j := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hentry i j) (abs_nonneg _)) (abs_nonneg _)
  have hb (i : ℕ) : loss f i * y i ^ 2 ≤ b i := by
    dsimp only [b, z]
    rw [sq_abs]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold loss
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => le_abs_self _) (by norm_num)
  have hm : Monotone M := by
    apply accum_mono (fun i j => (abs_nonneg _).trans (ha i j))
    intro i
    have h : 0 ≤ loss g i :=
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)
    exact mul_nonneg h (sq_nonneg _)
  have hp : Monotone (fun n => M n + form f n y) := by
    let a' := fun i j => a i j + entry f i j * y i * y j
    let b' := fun i => b i - loss f i * y i ^ 2
    have heq : (fun n => M n + form f n y) = accum a' b' := by
      funext n
      simp only [M, accum, a', b', form, sum_add_distrib, sum_sub_distrib]
      ring
    rw [heq]
    apply accum_mono _ (fun i => sub_nonneg.mpr (hb i))
    intro i j
    dsimp only [a']
    linarith only [(neg_le_abs _).trans (ha i j)]
  have hP (n : ℕ) : M n + form f n y ≤ 24*D * E := by
    have hf' := (form_error hD hf n y).trans
      (mul_le_mul_of_nonneg_left (hE n) (by positivity))
    linarith only [hM n, hf']
  obtain ⟨u, hu⟩ := increasing_limit hm hM
  obtain ⟨v, hv⟩ := increasing_limit hp hP
  refine ⟨v-u, ?_⟩
  simpa only [add_sub_cancel_left] using hv.sub hu

#print axioms form_limit
end
end Area
