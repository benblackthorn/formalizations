module

public import Cyc22PaleyEightNoSpareSevenChild
public import Cyc22PaleyNineComplete

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

variable {q : C22ProjectiveRoot} {L U V W : Shore} {A B : Signal}

theorem lift_row (h : L ⊆ U) (w : On q L W A B) : On q U W A B :=
  ⟨fun i e => lower h 0 (w.left i e),fun i e => lower h 1 (w.right i e),
    w.plus,w.minus,w.nontrivial⟩

/-- Reinsert the old row on a *new* nonzero relation from the parent.
The relation that certified the original defect is not claimed to
extend in the column direction. -/
theorem reinsert (p : (U,V) ∈ positiveSites q 8 9)
    (h : L ⊆ U) (child : (L,V) ∈ positiveSites q 7 9) :
    (U,V) ∈ deleted := by
  obtain ⟨W,hs,hw⟩ := actual_parent child
  obtain ⟨G,H,v⟩ := positive_solution hw
  obtain ⟨hu,hv⟩ := sizes p
  have hw₁ : W.card = 10 := (mem_shape.mp (Finset.mem_filter.mp hw).1).2
  obtain ⟨hd,hm⟩ := increase hs (by omega)
  obtain ⟨_,ha,hb⟩ := edge_bounds p
  have fit : Fits (U,W) := by
    change majority U + doubles W ≤ W.card ∧ doubles U + majority W ≤ W.card
    omega
  refine (deleted_iff q).mpr ⟨hv,W,hs,?_⟩
  rw [positiveSites]
  exact Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hw₁⟩,fit,
    positive_of_channels (q := q) (U := U) (V := W) (A := G) (B := H) (lift_row h v)⟩

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
