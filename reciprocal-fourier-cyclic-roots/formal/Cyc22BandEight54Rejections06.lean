module

public import Cyc22BandEight54Plan
import Cyc22BandEight54Reject096
import Cyc22BandEight54Reject097
import Cyc22BandEight54Reject098
import Cyc22BandEight54Reject099
import Cyc22BandEight54Reject100
import Cyc22BandEight54Reject101
import Cyc22BandEight54Reject102
import Cyc22BandEight54Reject103
import Cyc22BandEight54Reject104
import Cyc22BandEight54Reject105
import Cyc22BandEight54Reject106
import Cyc22BandEight54Reject107
import Cyc22BandEight54Reject108
import Cyc22BandEight54Reject109
import Cyc22BandEight54Reject110
import Cyc22BandEight54Reject111

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

theorem rejected48 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 48)).det = 0) :
    Has 48 s r := by
  revert hz
  fin_cases s
  · exact Project096.closed r
  · exact Project097.closed r

theorem rejected49 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 49)).det = 0) :
    Has 49 s r := by
  revert hz
  fin_cases s
  · exact Project098.closed r
  · exact Project099.closed r

theorem rejected50 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 50)).det = 0) :
    Has 50 s r := by
  revert hz
  fin_cases s
  · exact Project100.closed r
  · exact Project101.closed r

theorem rejected51 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 51)).det = 0) :
    Has 51 s r := by
  revert hz
  fin_cases s
  · exact Project102.closed r
  · exact Project103.closed r

theorem rejected52 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 52)).det = 0) :
    Has 52 s r := by
  revert hz
  fin_cases s
  · exact Project104.closed r
  · exact Project105.closed r

theorem rejected53 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 53)).det = 0) :
    Has 53 s r := by
  revert hz
  fin_cases s
  · exact Project106.closed r
  · exact Project107.closed r

theorem rejected54 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 54)).det = 0) :
    Has 54 s r := by
  revert hz
  fin_cases s
  · exact Project108.closed r
  · exact Project109.closed r

theorem rejected55 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 55)).det = 0) :
    Has 55 s r := by
  revert hz
  fin_cases s
  · exact Project110.closed r
  · exact Project111.closed r

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
