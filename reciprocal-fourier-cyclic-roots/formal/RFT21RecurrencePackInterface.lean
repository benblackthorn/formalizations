module

public import RFT21DeletionProjectInterface
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

/- Square packing. p is a projection onto V. The b_j are a basis
   of V, NOT assumed orthonormal for the bilinear pairing. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Recurrence
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Basis indices for the complex subspace. -/
abbrev Ix (V : Submodule ℂ (ι → ℂ)) := Fin (Module.finrank ℂ V)

/-- A projection onto the subspace, a basis and dual coordinate forms. -/
structure Packing (V : Submodule ℂ (ι → ℂ)) where
  /-- Columns of the chosen projection onto the subspace. -/
  p : ι → V
  proj : ∀ (v : V) (i : ι), (∑ j, (p j).val i * v.val j) = v.val i
  /-- Basis vectors used to expand elements of the subspace. -/
  b : Ix V → V
  expand : ∀ v : V, ∃ a : Ix V → ℂ, (∑ j, a j • b j) = v
  /-- Linear forms extracting the basis coefficients. -/
  read : Ix V → V →ₗ[ℂ] ℂ
  coord : ∀ j k, read j (b k) = if k = j then 1 else 0

/-- Projection and coordinates chosen using a finite basis. -/
@[expose] def packing (V : Submodule ℂ (ι → ℂ)) : Packing V := by
  let b := Module.finBasis ℂ V
  let r (j : Ix V) : V →ₗ[ℂ] ℂ :=
    { toFun := fun v => b.repr v j
      map_add' := by intro u v; rw [map_add]; rfl
      map_smul' := by intro t u; rw [map_smul]; rfl }
  let p := Classical.choose (project V)
  refine ⟨p,Classical.choose_spec (project V),b,
    fun v => ⟨fun i => b.repr v i,b.sum_repr v⟩,r,?_⟩
  intro j k
  exact b.repr_self_apply k j

variable {V : Submodule ℂ (ι → ℂ)} (P : Packing V)

omit [Fintype ι] [DecidableEq ι] in
theorem expand_at {κ : Type} [Fintype κ] (a : κ → ℂ) (b : κ → V)
    (i : ι) : (∑ k, a k • b k).val i = ∑ k, a k * (b k).val i := by
  let s : V →ₗ[ℂ] ℂ := (LinearMap.proj i).comp V.subtype
  change s (∑ k, a k • b k) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => s.map_smul _ _

omit [DecidableEq ι] in
theorem recover (v : V) : (∑ i, v.val i • P.p i) = v := by
  apply Subtype.ext
  funext i
  rw [expand_at,← P.proj v i]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

omit [DecidableEq ι] in
theorem read_vector (v : V) (j : Ix V) :
    (∑ i, P.read j (P.p i) * v.val i) = P.read j v := by
  calc
    _ = ∑ i, P.read j (v.val i • P.p i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
    _ = _ := by rw [← map_sum,recover P]

end Deletion.Recurrence
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
