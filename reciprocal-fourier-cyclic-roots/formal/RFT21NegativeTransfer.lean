module

public import RFT21NegativeBilinear
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Algebra.Module.Submodule.Basic

public section

/- The kernel depends on M and on every heavy dual multiplier. It is
   a subspace, not an ideal. We never multiply two projected factors. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open scoped Classical

private theorem split_space {R : Type*} [AddCommGroup R] [Module ℂ R]
    (V : Submodule ℂ R) :
    ∃ π : R →ₗ[ℂ] R, (∀ z ∈ V, π z = 0) ∧ (∀ z, z - π z ∈ V) := by
  obtain ⟨U,hu⟩ := V.exists_isCompl
  let π : R →ₗ[ℂ] R := LinearMap.id - V.subtype.comp (V.projectionOnto U hu)
  refine ⟨π,?_,?_⟩
  · intro z hz
    change z - (V.projectionOnto U hu (⟨z,hz⟩ : V)).val = 0
    rw [Submodule.projectionOnto_apply_left]
    exact sub_self _
  · intro z
    change z - (z - (V.projectionOnto U hu z).val) ∈ V
    rw [sub_sub_cancel]
    exact (V.projectionOnto U hu z).property

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (r : ℝ)

/-- Elements that enter the given subspace after each specified dual multiplication. -/
def transferSpace (W : Submodule ℂ (Graph G r)) (M : Graph G r)
    (H : Finset (Label G)) : Submodule ℂ (Graph G r) where
  carrier := {z | ∀ i ∈ H, M * against G (reciprocal G r) i * z ∈ W}
  zero_mem' := by
    intro i _
    rw [mul_zero]
    exact W.zero_mem
  add_mem' := by
    intro a b ha hb i hi
    rw [mul_add]
    exact W.add_mem (ha i hi) (hb i hi)
  smul_mem' := by
    intro c a ha i hi
    rw [mul_smul_comm]
    exact W.smul_mem c (ha i hi)

theorem weighted_step (W : Submodule ℂ (Graph G r)) (M : Graph G r)
    (H : Finset (Label G))
    (light : ∀ i ∈ H, ∀ j ∉ H,
      M * against G (reciprocal G r) i * forms G (source G r) j ∈ W)
    (nz : (∑ i ∈ H, charges G r i) ≠ 0) : M ∈ W := by
  let X := source G r
  let Y := reciprocal G r
  let c := algebraMap ℂ (Graph G r)
  obtain ⟨π,kill,rem⟩ := split_space (transferSpace G r W M H)
  have empty : (∑ i ∈ H, forms G (π ∘ X) i * against G Y i) = 0 := by
    have hh : H = Finset.univ.filter (fun i => i ∈ H) := by ext; simp
    rw [hh,Finset.sum_filter]
    refine Eq.trans ?_ (annihilates_over G (π ∘ X) Y)
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ H
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj,projected_form,kill _ (show forms G X j ∈ transferSpace G r W M H
        from fun i hi => light i hi j hj),zero_mul]
  have tot : (∑ i ∈ H, (c (charges G r i) * M -
      M * (forms G (π ∘ X) i * against G Y i))) ∈ W := by
    apply W.sum_mem
    intro i hi
    have align : c (charges G r i) * M - M * (forms G (π ∘ X) i * against G Y i) =
        M * against G Y i * (forms G X i - π (forms G X i)) := by
      dsimp only [X,Y,c]
      rw [projected_form,← marked_row G r i]
      ring
    rw [align]
    exact rem (forms G X i) i hi
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,empty,
    mul_zero,sub_zero,← map_sum] at tot
  have scale : (∑ i ∈ H, charges G r i) • M ∈ W := by
    rw [Algebra.smul_def (∑ i ∈ H, charges G r i) M]
    exact tot
  have cancel := W.smul_mem (∑ i ∈ H, charges G r i)⁻¹ scale
  rw [smul_smul,inv_mul_cancel₀ nz,one_smul] at cancel
  exact cancel

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
