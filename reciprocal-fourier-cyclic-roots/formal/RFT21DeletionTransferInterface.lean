module

public import RFT21DeletionProjectInterface

public section

/- A is any commutative parameter algebra. Multiplying the bounded
   submodule by inverse charges takes place in A, not its fraction
   field. Only the auxiliary space is split, over the scalar field. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A R : Type*} [CommRing A] [CommRing R]
variable [Algebra ℂ A] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]

private theorem separate (C : Submodule ℂ R) :
    ∃ P : R →ₗ[ℂ] R, (∀ v ∈ C, P v = 0) ∧ (∀ v, v - P v ∈ C) := by
  obtain ⟨B,h⟩ := C.exists_isCompl
  let P : R →ₗ[ℂ] R := LinearMap.id - C.subtype.comp (C.projectionOnto B h)
  refine ⟨P,?_,?_⟩
  · intro v hv
    change v - (C.projectionOnto B h (⟨v,hv⟩ : C).val).val = 0
    rw [Submodule.projectionOnto_apply_left]
    exact sub_self _
  · intro v
    change v - (v - (C.projectionOnto B h v).val) ∈ C
    rw [sub_sub_cancel]
    exact (C.projectionOnto B h v).property

/-- Common preimage of the submodule under the indicated weighted dual multipliers. -/
@[expose] def multiplier (W : Submodule A R) (M : R) (d : ι → R)
    (H : Finset ι) : Submodule ℂ R where
  carrier := {v | ∀ i ∈ H, M * d i * v ∈ W}
  zero_mem' := by
    intro i _
    rw [mul_zero]
    exact W.zero_mem
  add_mem' := by
    intro x y hx hy i hi
    rw [mul_add]
    exact W.add_mem (hx i hi) (hy i hi)
  smul_mem' := by
    intro c v hv i hi
    rw [mul_smul_comm]
    exact (W.restrictScalars ℂ).smul_mem c (hv i hi)

theorem exceptional_step {e : ι} {x : ι → R} (rel : relation e x)
    (W : Submodule A R) (M : R) (light : ∀ i, i ≠ e → M * x i ∈ W) :
    M * x e ∈ W := by
  obtain ⟨c,hc,h⟩ := rel
  let C := W.restrictScalars ℂ
  have eq : (∑ j, c j • (M * x j)) = 0 := by
    simpa only [Finset.mul_sum,mul_smul_comm,mul_zero] using
      congrArg (fun z => M * z) h
  rw [← Finset.add_sum_erase Finset.univ (fun j => c j • (M * x j))
    (Finset.mem_univ e)] at eq
  have rest : (∑ j ∈ Finset.univ.erase e, c j • (M * x j)) ∈ C := by
    apply C.sum_mem
    intro j hj
    exact C.smul_mem _ (light j (Finset.mem_erase.mp hj).1)
  have one : c e • (M * x e) ∈ C := by
    have e' : c e • (M * x e) = 0 - (∑ j ∈ Finset.univ.erase e, c j • (M * x j)) :=
      eq_sub_iff_add_eq.mpr eq
    rw [e']
    exact C.sub_mem C.zero_mem rest
  have done := C.smul_mem (c e)⁻¹ one
  rw [smul_smul,inv_mul_cancel₀ hc,one_smul] at done
  exact done

theorem heavy_step (x d : ι → R) (w : ι → A)
    (rows : ∀ i, x i * d i = algebraMap A R (w i))
    (ann : ∀ P : R →ₗ[ℂ] R, ∑ i, P (x i) * d i = 0)
    (W : Submodule A R) (M : R) (H : Finset ι)
    (light : ∀ i ∈ H, ∀ j ∉ H, M * d i * x j ∈ W)
    (unit : ∃ c : A, c * (∑ i ∈ H, w i) = 1) : M ∈ W := by
  obtain ⟨P,kill,rem⟩ := separate (multiplier W M d H)
  have zero : (∑ i ∈ H, P (x i) * d i) = 0 := by
    have filter : H = Finset.univ.filter (fun i => i ∈ H) := by ext; simp
    rw [filter,Finset.sum_filter]
    refine Eq.trans ?_ (ann P)
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ H
    · rw [ite_eq_left hj]
    · have member : x j ∈ multiplier W M d H := fun i hi => light i hi j hj
      rw [ite_eq_right hj,kill (x j) member,zero_mul]
  have tot : (∑ i ∈ H, (algebraMap A R (w i) * M - M * (P (x i) * d i))) ∈ W := by
    apply W.sum_mem
    intro i hi
    have align : algebraMap A R (w i) * M - M * (P (x i) * d i) =
        M * d i * (x i - P (x i)) := by
      rw [← rows i]
      ring
    rw [align]
    exact rem (x i) i hi
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,zero,mul_zero,
    sub_zero,← map_sum] at tot
  have multiple : (∑ i ∈ H, w i) • M ∈ W := by
    rw [Algebra.smul_def]
    exact tot
  obtain ⟨c,hc⟩ := unit
  have res := W.smul_mem c multiple
  rw [smul_smul,hc,one_smul] at res
  exact res

end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
