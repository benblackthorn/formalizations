module

public import Cyc22EraseDegreeSpanInterface
public import RFT21IntervalMatchInterface
import RFT21ReadbackSeparationInterface
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section
noncomputable section

namespace Cyc22.LengthInterface.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open scoped BigOperators Classical

variable (q : ℂ)

private theorem block_lower (J : Finset Mark) (i : Mark) :
    Cap.block (L q) J ≤ Cap.block (L q) (insert i J) := by
  unfold Cap.block
  apply Submodule.span_mono
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨j, Finset.mem_insert_of_mem hj, rfl⟩

private theorem block_upper (J : Finset Mark) (i : Mark) (hi : L q i ∈ Cap.block (L q) J) :
    Cap.block (L q) (insert i J) ≤ Cap.block (L q) J := by
  change Submodule.span ℂ ((L q) '' (↑(insert i J) : Set Mark)) ≤ Cap.block (L q) J
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  change j ∈ insert i J at hj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact hi
  · exact Submodule.subset_span ⟨j,hj,rfl⟩

theorem flat (J : Finset Mark) (i : Mark) :
    Cap.rowRank (L q) (insert i J) = Cap.rowRank (L q) J ↔
      ∀ v : V q, Interval.holds id J v.val → v.val i = 0 := by
  let E := Cap.coordinates G
  let : Module.Finite ℂ (Cap.Test G) :=
    Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective
  constructor
  · intro eq v zero
    have same : Cap.block (L q) J = Cap.block (L q) (insert i J) :=
      Submodule.eq_of_le_of_finrank_eq (block_lower q J i) eq.symm
    have mem : L q i ∈ Cap.block (L q) J := by
      rw [same]
      exact Submodule.subset_span ⟨i,Finset.mem_insert_self _ _,rfl⟩
    obtain ⟨x,hx⟩ := v.property
    rw [← hx] at zero ⊢
    exact on_span q J x zero mem
  · intro zero
    have mem : L q i ∈ Cap.block (L q) J := by
      by_contra no
      obtain ⟨x,hx,nz⟩ := Readback.apart G _ _ no
      apply nz
      refine zero ⟨_,member q x⟩ ?_
      intro j hj
      exact hx (L q j) (Submodule.subset_span ⟨j,hj,rfl⟩)
    exact congrArg (fun U : Submodule ℂ (Cap.Test G) => Module.finrank ℂ U)
      (le_antisymm (block_upper q J i mem) (block_lower q J i))

theorem original_match :
    Interval.Match (Cap.rowRank (L q)) ∅ Finset.univ id (V q) := by
  refine ⟨⟨fun _ _ h => h,fun i => Finset.mem_univ i,fun j _ => ⟨j,rfl⟩⟩,?_⟩
  intro J _ i
  rw [Finset.empty_union]
  exact flat q J i

end Cyc22.LengthInterface.Nonresonant
end
