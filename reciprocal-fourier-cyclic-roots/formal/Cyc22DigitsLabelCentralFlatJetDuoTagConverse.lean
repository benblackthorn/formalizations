module

public import Cyc22DigitsLabelCentralFlatJetDuoTagA0
public import Cyc22DigitsLabelCentralFlatJetDuoTagA1
public import Cyc22DigitsLabelCentralFlatJetDuoTagA2
public import Cyc22DigitsLabelCentralFlatJetDuoTagA3
public import Cyc22DigitsLabelCentralFlatJetDuoTagB0
public import Cyc22DigitsLabelCentralFlatJetDuoTagB1
public import Cyc22DigitsLabelCentralFlatJetDuoTagB2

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

theorem axial_silent (w : Fin 4) : (axial w).Silent := by
  refine aperture_silent (axial_apart w) (axial_columns w).2.2.1 ?_
  fin_cases w
  · exact axial_row_0
  · exact axial_row_1
  · exact axial_row_2
  exact axial_row_3

theorem oblique_silent (w : Fin 3) : (oblique w).Silent := by
  refine aperture_silent (oblique_apart w) (oblique_columns w).2.2.1 ?_
  fin_cases w
  · exact oblique_row_0
  · exact oblique_row_1
  exact oblique_row_2

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
