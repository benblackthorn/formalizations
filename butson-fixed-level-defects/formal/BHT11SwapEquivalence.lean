module

public import BHT11SwapLayers

import Mathlib.LinearAlgebra.Dimension.Constructions

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/-! Only one family of coefficients on State is used, including in
the joint system. The inverse is analysis in x at the recorded h. -/
noncomputable section
open Butson.ShiftChart.Frequency
namespace Butson.ShiftChart.Swap.Graph

variable {U : F → Prop} {S : Set Fˣ} {ξ : ℂ}

/-- Decompose component functions into the neutral phase sectors at each first frequency. -/
def slices (hz : IsPrimitiveRoot ξ 5) (ok : matchesUnits U S) :
    values U ≃ₗ[ℂ] (∀ h : F, ↥(sector ξ perm zeroD S h 0)) where
  toFun f h := ⟨basis hz (cut f.val h), (layers hz ok f.val).mp f.property h⟩
  invFun z := ⟨fun x => (basis hz).symm (z x.p).val x.s x.i x.q, by
    apply (layers hz ok _).mpr
    intro h
    change basis hz ((basis hz).symm (z h).val) ∈ sector ξ perm zeroD S h 0
    rw [LinearEquiv.apply_symm_apply]
    exact (z h).property⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    rcases x with ⟨s,i,h,q⟩
    exact congrArg (fun g : VAt 5 => g s i q) ((basis hz).symm_apply_apply (cut f.val h))
  right_inv z := by
    funext h
    apply Subtype.ext
    exact (basis hz).apply_symm_apply (z h).val
  map_add' f g := by
    funext h
    apply Subtype.ext
    exact map_add (basis hz) (cut f.val h) (cut g.val h)
  map_smul' c f := by
    funext h
    apply Subtype.ext
    exact map_smul (basis hz) c (cut f.val h)

theorem rank_sum (hz : IsPrimitiveRoot ξ 5) (ok : matchesUnits U S)
    {L : Type} [Fintype L] (C : Certificate U L) :
    (∑ h : F, Module.finrank ℂ (sector ξ perm zeroD S h 0)) = Fintype.card L := by
  have eq := (slices hz ok).finrank_eq.symm
  rw [Module.finrank_pi_fintype, components_dim C] at eq
  exact eq

end Butson.ShiftChart.Swap.Graph
end
