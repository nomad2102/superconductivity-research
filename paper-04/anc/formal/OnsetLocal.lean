import OnsetBranch
import OnsetChord

/- At the singular coupling, projection of the chord equation onto
   the left kernel gives β δq = 0. This gives an invertible chord at
   the base point and hence uniqueness in a whole neighborhood. -/
namespace Onset.Branch
open Matrix Finset Gap Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

def baseState (ξ : Vect) : State := (ξ,fun _ => 1,0)

variable {l : ℝ} {ξ z : Vect}

theorem kernel_unfold (l : ℝ) (v : Vect) (i : I) :
    (eisM l *ᵥ v) i = (eisD i + ∑ j, eisB l i j) * v i - applyRow (eisA l) v i := by
  simp [mulVec,dotProduct,eisM,applyRow,sub_mul,ite_mul,sum_sub_distrib]

theorem base_zero (hξ : eisM l *ᵥ ξ = 0) (hξ0 : ξ 0 = 1) :
    G l (baseState ξ) = 0 := by
  apply (G_zero_iff l ξ (fun _ => 1) 0).mpr
  refine ⟨?_, by simp, hξ0⟩
  intro i
  have hi := congrFun hξ i
  rw [kernel_unfold, Pi.zero_apply, sub_eq_zero] at hi
  simpa [applyRow] using hi

theorem head_kernel (hl : Holds coupling ((T : ℝ)*l)) {v : Vect}
    (hv : eisM l *ᵥ v = 0) (h0 : v 0 = 0) : v = 0 := by
  have he : ((U : ℝ) • eisM l) *ᵥ v = 0 := by rw [Matrix.smul_mulVec_assoc, hv, smul_zero]
  funext i
  have hm (i j : I) : Holds (M i j) (((U : ℝ) • eisM l) i j) := by
    rw [smul_apply, smul_eq_mul]
    exact M_ok hl i j
  have h := weighted_error hm right_faces
    (by decide) (by decide) he i
  rw [h0,zero_mul,sub_zero,abs_zero,zero_mul,abs_nonpos_iff] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num [V])

theorem kernel_unique (hl : Holds coupling ((T : ℝ)*l))
    (hξ : eisM l *ᵥ ξ = 0) (hξ0 : ξ 0 = 1) (v : Vect)
    (h0 : v 0 = 1) (hv : ∀ i, Gap.diag eisD (eisB l) i * v i = applyRow (eisA l) v i) :
    v = ξ := by
  have he : eisM l *ᵥ v = 0 := by
    funext i
    rw [kernel_unfold, Pi.zero_apply, sub_eq_zero]
    exact hv i
  apply sub_eq_zero.mp
  exact head_kernel hl (by rw [Matrix.mulVec_sub,he,hξ,sub_self])
    (by rw [Pi.sub_apply,h0,hξ0,sub_self])

theorem normalized_unique (hl : Holds coupling ((T : ℝ)*l))
    (hξ : eisM l *ᵥ ξ = 0) (hξ0 : ξ 0 = 1) {v : Vect}
    (hv : G l (baseState v) = 0) : v = ξ := by
  obtain ⟨h,_,h0⟩ := (G_zero_iff l v (fun _ => 1) 0).mp hv
  exact kernel_unique hl hξ hξ0 v h0 (fun i => by simpa [Gap.diag,applyRow] using h i)

theorem left_project (hz : (eisM l)ᵀ *ᵥ z = 0) (v : Vect) :
    ∑ i, z i * applyRow (eisA l) v i =
    ∑ i, z i * ((eisD i + ∑ j, eisB l i j) * v i) := by
  have he (j : I) : ∑ i, z i * eisA l i j = z j * (eisD j + ∑ k, eisB l j k) := by
    have h := congrFun hz j
    simp only [mulVec,dotProduct,eisM,transpose_apply,of_apply,sub_mul,ite_mul,
      zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,Pi.zero_apply,sub_eq_zero] at h
    rw [mul_comm, h]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  unfold applyRow
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_assoc (z j) (eisD j + ∑ k, eisB l j k), ← he, sum_mul]
  exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem action_kernel (hl : Holds coupling ((T : ℝ)*l))
    (hz : (eisM l)ᵀ *ᵥ z = 0) (hb : 0 < cubicAt l ξ z)
    {d : State} (hd : action l (baseState ξ) (baseState ξ) d = 0) : d = 0 := by
  obtain ⟨v,t,q⟩ := d
  have h1 (i : I) := congrFun (congrArg Prod.fst hd) i
  have h2 (i : I) := congrFun (congrArg (fun p : State => p.2.1) hd) i
  have h3 : v 0 = 0 := congrArg (fun p : State => p.2.2) hd
  have ht (i : I) : t i = -q/2 * (ξ i)^2 := by
    have h := h2 i
    simp [action,baseState] at h
    linarith only [h]
  have he (i : I) :
      (eisD i + ∑ j, eisB l i j) * v i + ξ i * applyRow (eisB l) t i =
      applyRow (eisA l) (fun j => v j + ξ j * t j) i := by
    simpa [action,baseState,applyRow,sub_eq_zero] using h1 i
  have hq : q = 0 := by
    have hp := left_project hz (fun j => v j + ξ j * t j)
    simp_rw [← he] at hp
    have hzero : q * cubicAt l ξ z = 0 := by
      rw [← sub_eq_zero, ← sum_sub_distrib] at hp
      rw [← hp, cubicAt, ← mul_div_assoc, mul_sum, sum_div]
      apply sum_congr rfl
      intro i _
      have hBt : applyRow (eisB l) t i = -q/2 * ∑ j, eisB l i j * (ξ j)^2 := by
        rw [applyRow, mul_sum]
        exact sum_congr rfl fun j _ => by rw [ht j]; ring
      rw [hBt, ht i]
      ring
    exact (mul_eq_zero.mp hzero).resolve_right hb.ne'
  have ht0 : t = 0 := by funext i; simp [ht,hq]
  have hv : eisM l *ᵥ v = 0 := by
    funext i
    rw [kernel_unfold, Pi.zero_apply, sub_eq_zero]
    simpa [ht0,applyRow] using he i
  rw [head_kernel hl hv h3, ht0, hq]
  rfl

theorem base_det (hl : Holds coupling ((T : ℝ)*l))
    (hz : (eisM l)ᵀ *ᵥ z = 0) (hb : 0 < cubicAt l ξ z) :
    (J l (baseState ξ) (baseState ξ)).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b he
  have h : J l (baseState ξ) (baseState ξ) *ᵥ pack (unpack (a-b)) = 0 := by
    rw [pack_unpack, Matrix.mulVec_sub, he, sub_self]
  rw [J_action, ← pack_zero] at h
  have hzero := action_kernel hl hz hb (pack_injective h)
  apply sub_eq_zero.mp
  rw [← pack_unpack (a-b), hzero, pack_zero]

private lemma injective_near {α ι : Type} [TopologicalSpace α] [Fintype ι] [DecidableEq ι]
    {F : α → Matrix ι ι ℝ} (hf : Continuous F) (a : α) {N : Matrix ι ι ℝ}
    (hn : N.det ≠ 0) (ha : F a = N) :
    ∀ᶠ x in 𝓝 a, Function.Injective (F x).mulVec := by
  have he : (F a).det ≠ 0 := by rw [ha]; exact hn
  have h : ∀ᶠ x in 𝓝 a, (F x).det ≠ 0 :=
    (hf.matrix_det.continuousAt (x := a)).eventually_ne he
  filter_upwards [h] with x hx
  exact Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (F x)).mpr (isUnit_iff_ne_zero.mpr hx))

theorem local_unique (hl : Holds coupling ((T : ℝ)*l))
    (hz : (eisM l)ᵀ *ᵥ z = 0) (hb : 0 < cubicAt l ξ z) :
    ∀ᶠ p : ℝ × State × State in 𝓝 (l, baseState ξ, baseState ξ),
      G p.1 p.2.1 = G p.1 p.2.2 → p.2.1 = p.2.2 := by
  have h := injective_near continuous_J (l, baseState ξ, baseState ξ)
    (N := J l (baseState ξ) (baseState ξ)) (base_det hl hz hb) rfl
  filter_upwards [h] with p hinj he
  have hch := chord_action p.1 p.2.1 p.2.2
  rw [he,sub_self,pack_zero] at hch
  apply sub_eq_zero.mp
  apply pack_injective
  apply hinj
  rw [hch,pack_zero,Matrix.mulVec_zero]

#print axioms base_zero
#print axioms kernel_unique
#print axioms normalized_unique
#print axioms base_det
#print axioms local_unique
end
end Onset.Branch
