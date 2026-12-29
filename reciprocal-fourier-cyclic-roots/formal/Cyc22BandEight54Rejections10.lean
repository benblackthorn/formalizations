module

public import Cyc22BandEight54Plan
import Cyc22BandEight54Reject160
import Cyc22BandEight54Reject161
import Cyc22BandEight54Reject162
import Cyc22BandEight54Reject163
import Cyc22BandEight54Reject164
import Cyc22BandEight54Reject165
import Cyc22BandEight54Reject166
import Cyc22BandEight54Reject167
import Cyc22BandEight54Reject168
import Cyc22BandEight54Reject169
import Cyc22BandEight54Reject170
import Cyc22BandEight54Reject171
import Cyc22BandEight54Reject172
import Cyc22BandEight54Reject173
import Cyc22BandEight54Reject174
import Cyc22BandEight54Reject175

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

theorem rejected80 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 80)).det = 0) :
    Has 80 s r := by
  revert hz
  fin_cases s
  · exact Project160.closed r
  · exact Project161.closed r

theorem rejected81 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 81)).det = 0) :
    Has 81 s r := by
  revert hz
  fin_cases s
  · exact Project162.closed r
  · exact Project163.closed r

theorem rejected82 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 82)).det = 0) :
    Has 82 s r := by
  revert hz
  fin_cases s
  · exact Project164.closed r
  · exact Project165.closed r

theorem rejected83 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 83)).det = 0) :
    Has 83 s r := by
  revert hz
  fin_cases s
  · exact Project166.closed r
  · exact Project167.closed r

theorem rejected84 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 84)).det = 0) :
    Has 84 s r := by
  revert hz
  fin_cases s
  · exact Project168.closed r
  · exact Project169.closed r

theorem rejected85 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 85)).det = 0) :
    Has 85 s r := by
  revert hz
  fin_cases s
  · exact Project170.closed r
  · exact Project171.closed r

theorem rejected86 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 86)).det = 0) :
    Has 86 s r := by
  revert hz
  fin_cases s
  · exact Project172.closed r
  · exact Project173.closed r

theorem rejected87 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 87)).det = 0) :
    Has 87 s r := by
  revert hz
  fin_cases s
  · exact Project174.closed r
  · exact Project175.closed r

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
