module

public import Cyc22DigitsLabelCentralFlatJetDuoTagCover

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- Zero sum of the three point tests at zero, five and six for each output. -/
abbrev ApertureRow (X : DuoPlate) :=
  ∀ x, X.atom x 0+(X.atom x 5+X.atom x 6) = 0

theorem aperture_silent (hd : Disjoint (Sites X.y) (Sites X.t)) (hn : X.N = shiftNeg)
    (he : X.ApertureRow) : X.Silent := by
  apply (silent_iff_remaining hd).mpr
  intro x
  rw [hn,shiftNeg,Finset.sum_insert (by decide : (0 : F) ∉ ({5,6} : Keys)),
    Finset.sum_pair (by decide : (5 : F) ≠ 6)]
  exact he x

theorem axial_clean (w : Fin 4) : (axial w).Cleanly := by
  fin_cases w <;> exact ⟨by decide,by decide,by constructor <;> decide⟩

theorem oblique_clean (w : Fin 3) : (oblique w).Cleanly := by
  fin_cases w <;> exact ⟨by decide,by decide,by constructor <;> decide⟩

theorem axial_apart (w : Fin 4) : Disjoint (Sites (axial w).y) (Sites (axial w).t) := by
  fin_cases w <;> decide

theorem oblique_apart (w : Fin 3) : Disjoint (Sites (oblique w).y) (Sites (oblique w).t) := by
  fin_cases w <;> decide

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
