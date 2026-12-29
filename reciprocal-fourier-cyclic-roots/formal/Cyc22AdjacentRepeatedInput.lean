module

public import Cyc22PaleyAdjacentInput
import Cyc22PaleyAdjacentSeven
import Cyc22SevenAdjacentEight
import Cyc22IntegralDecoderReadback
import Cyc22RestActual

/-! Construct the original Input with exactly the three outstanding fields. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.RepeatedJoin

open Legendre.Kary.Signed.Laurent.FourierNewton

theorem fill_input (q : C22ProjectiveRoot)
    (twelve : ((other q).filter fun p => 6 < majority p.1).card = 9680 + 152460 + 72600)
    (reverse : ((other q).filter fun p => ¬ 6 < majority p.1).card = 36300 + 48400)
    (plane : ((majorSix q).filter fun p => doubles p.2 = 0).card = 94380) :
    Input q :=
  { seven := seven_residual q
    eight := SevenOne.Adjacent.eight q
    twelve := twelve
    reverse := reverse
    plane := plane
    one := IntegralJet.one_double_count q
    rest := TwoDouble.Top.rest_count q }

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.RepeatedJoin
