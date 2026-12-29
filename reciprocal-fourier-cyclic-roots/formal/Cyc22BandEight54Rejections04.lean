module

public import Cyc22BandEight54Plan
import Cyc22BandEight54Reject064
import Cyc22BandEight54Reject065
import Cyc22BandEight54Reject066
import Cyc22BandEight54Reject067
import Cyc22BandEight54Reject068
import Cyc22BandEight54Reject069
import Cyc22BandEight54Reject070
import Cyc22BandEight54Reject071
import Cyc22BandEight54Reject072
import Cyc22BandEight54Reject073
import Cyc22BandEight54Reject074
import Cyc22BandEight54Reject075
import Cyc22BandEight54Reject076
import Cyc22BandEight54Reject077
import Cyc22BandEight54Reject078
import Cyc22BandEight54Reject079

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

theorem rejected32 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 32)).det = 0) :
    Has 32 s r := by
  revert hz
  fin_cases s
  · exact Project064.closed r
  · exact Project065.closed r

theorem rejected33 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 33)).det = 0) :
    Has 33 s r := by
  revert hz
  fin_cases s
  · exact Project066.closed r
  · exact Project067.closed r

theorem rejected34 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 34)).det = 0) :
    Has 34 s r := by
  revert hz
  fin_cases s
  · exact Project068.closed r
  · exact Project069.closed r

theorem rejected35 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 35)).det = 0) :
    Has 35 s r := by
  revert hz
  fin_cases s
  · exact Project070.closed r
  · exact Project071.closed r

theorem rejected36 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 36)).det = 0) :
    Has 36 s r := by
  revert hz
  fin_cases s
  · exact Project072.closed r
  · exact Project073.closed r

theorem rejected37 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 37)).det = 0) :
    Has 37 s r := by
  revert hz
  fin_cases s
  · exact Project074.closed r
  · exact Project075.closed r

theorem rejected38 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 38)).det = 0) :
    Has 38 s r := by
  revert hz
  fin_cases s
  · exact Project076.closed r
  · exact Project077.closed r

theorem rejected39 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 39)).det = 0) :
    Has 39 s r := by
  revert hz
  fin_cases s
  · exact Project078.closed r
  · exact Project079.closed r

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
