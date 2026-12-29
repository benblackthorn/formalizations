module

public import Cyc22PlaneOuter

/-! The only possible projection of the actual ordered column mask. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem both_five {q : C22ProjectiveRoot} {U V : Shore} (m : Member q U V) :
    (keys V 0).card = 5 ∧ (keys V 1).card = 5 := by
  rcases width m with h | ⟨d, e⟩
  · exact h
  obtain ⟨X, Y, _, xh, yh, dxy, A, B, g⟩ := original_signs m
  have rows : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp (dxy.trans d))
  have columns : Disjoint (keys V 0) (keys V 1) := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp ((key_inter V).trans (details m).2.2.2.1))
  rcases e with ⟨cc, dd⟩ | ⟨dd, cc⟩
  · exact (exclude_eight g rows columns xh yh cc dd).elim
  · exact (exclude_eight g.exchange rows columns.symm xh yh dd cc).elim

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
