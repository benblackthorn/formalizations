module

public import Cyc22BandEight54Plan
import Cyc22BandEight54Reject032
import Cyc22BandEight54Reject033
import Cyc22BandEight54Reject034
import Cyc22BandEight54Reject035
import Cyc22BandEight54Reject036
import Cyc22BandEight54Reject037
import Cyc22BandEight54Reject038
import Cyc22BandEight54Reject039
import Cyc22BandEight54Reject040
import Cyc22BandEight54Reject041
import Cyc22BandEight54Reject042
import Cyc22BandEight54Reject043
import Cyc22BandEight54Reject044
import Cyc22BandEight54Reject045
import Cyc22BandEight54Reject046
import Cyc22BandEight54Reject047

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

theorem rejected16 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 16)).det = 0) :
    Has 16 s r := by
  revert hz
  fin_cases s
  · exact Project032.closed r
  · exact Project033.closed r

theorem rejected17 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 17)).det = 0) :
    Has 17 s r := by
  revert hz
  fin_cases s
  · exact Project034.closed r
  · exact Project035.closed r

theorem rejected18 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 18)).det = 0) :
    Has 18 s r := by
  revert hz
  fin_cases s
  · exact Project036.closed r
  · exact Project037.closed r

theorem rejected19 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 19)).det = 0) :
    Has 19 s r := by
  revert hz
  fin_cases s
  · exact Project038.closed r
  · exact Project039.closed r

theorem rejected20 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 20)).det = 0) :
    Has 20 s r := by
  revert hz
  fin_cases s
  · exact Project040.closed r
  · exact Project041.closed r

theorem rejected21 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 21)).det = 0) :
    Has 21 s r := by
  revert hz
  fin_cases s
  · exact Project042.closed r
  · exact Project043.closed r

theorem rejected22 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 22)).det = 0) :
    Has 22 s r := by
  revert hz
  fin_cases s
  · exact Project044.closed r
  · exact Project045.closed r

theorem rejected23 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 23)).det = 0) :
    Has 23 s r := by
  revert hz
  fin_cases s
  · exact Project046.closed r
  · exact Project047.closed r

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
