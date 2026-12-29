module

public import Cyc22BandEight54Plan
import Cyc22BandEight54Reject048
import Cyc22BandEight54Reject049
import Cyc22BandEight54Reject050
import Cyc22BandEight54Reject051
import Cyc22BandEight54Reject052
import Cyc22BandEight54Reject053
import Cyc22BandEight54Reject054
import Cyc22BandEight54Reject055
import Cyc22BandEight54Reject056
import Cyc22BandEight54Reject057
import Cyc22BandEight54Reject058
import Cyc22BandEight54Reject059
import Cyc22BandEight54Reject060
import Cyc22BandEight54Reject061
import Cyc22BandEight54Reject062
import Cyc22BandEight54Reject063

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

theorem rejected24 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 24)).det = 0) :
    Has 24 s r := by
  revert hz
  fin_cases s
  · exact Project048.closed r
  · exact Project049.closed r

theorem rejected25 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 25)).det = 0) :
    Has 25 s r := by
  revert hz
  fin_cases s
  · exact Project050.closed r
  · exact Project051.closed r

theorem rejected26 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 26)).det = 0) :
    Has 26 s r := by
  revert hz
  fin_cases s
  · exact Project052.closed r
  · exact Project053.closed r

theorem rejected27 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 27)).det = 0) :
    Has 27 s r := by
  revert hz
  fin_cases s
  · exact Project054.closed r
  · exact Project055.closed r

theorem rejected28 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 28)).det = 0) :
    Has 28 s r := by
  revert hz
  fin_cases s
  · exact Project056.closed r
  · exact Project057.closed r

theorem rejected29 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 29)).det = 0) :
    Has 29 s r := by
  revert hz
  fin_cases s
  · exact Project058.closed r
  · exact Project059.closed r

theorem rejected30 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 30)).det = 0) :
    Has 30 s r := by
  revert hz
  fin_cases s
  · exact Project060.closed r
  · exact Project061.closed r

theorem rejected31 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 31)).det = 0) :
    Has 31 s r := by
  revert hz
  fin_cases s
  · exact Project062.closed r
  · exact Project063.closed r

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
