module

public import Cyc22DigitsLabelCentralFlatQuadSevenGroup0
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup1
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup2
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup3
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup4
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup5
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup6
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup7
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup8
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup9
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup10
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup11
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup12
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup13
public import Cyc22DigitsLabelCentralFlatQuadSevenGroup14

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

/-- All 73 scalar budgets. Neither the candidate lower count
nor the final sum of the proposed budgets appears in this proof. -/
theorem full_funding : Funded := by
  intro i
  fin_cases i
  · exact settled0
  · exact settled1
  · exact settled2
  · exact settled3
  · exact settled4
  · exact settled5
  · exact settled6
  · exact settled7
  · exact settled8
  · exact settled9
  · exact settled10
  · exact settled11
  · exact settled12
  · exact settled13
  · exact settled14

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
