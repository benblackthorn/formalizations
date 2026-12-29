module

public import Cyc22BandEight54Plan
import Cyc22BandEight54Reject000
import Cyc22BandEight54Reject001
import Cyc22BandEight54Reject002
import Cyc22BandEight54Reject003
import Cyc22BandEight54Reject004
import Cyc22BandEight54Reject005
import Cyc22BandEight54Reject006
import Cyc22BandEight54Reject007
import Cyc22BandEight54Reject008
import Cyc22BandEight54Reject009
import Cyc22BandEight54Reject010
import Cyc22BandEight54Reject011
import Cyc22BandEight54Reject012
import Cyc22BandEight54Reject013
import Cyc22BandEight54Reject014
import Cyc22BandEight54Reject015

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

theorem rejected00 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 0)).det = 0) :
    Has 0 s r := by
  revert hz
  fin_cases s
  · exact Project000.closed r
  · exact Project001.closed r

theorem rejected01 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 1)).det = 0) :
    Has 1 s r := by
  revert hz
  fin_cases s
  · exact Project002.closed r
  · exact Project003.closed r

theorem rejected02 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 2)).det = 0) :
    Has 2 s r := by
  revert hz
  fin_cases s
  · exact Project004.closed r
  · exact Project005.closed r

theorem rejected03 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 3)).det = 0) :
    Has 3 s r := by
  revert hz
  fin_cases s
  · exact Project006.closed r
  · exact Project007.closed r

theorem rejected04 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 4)).det = 0) :
    Has 4 s r := by
  revert hz
  fin_cases s
  · exact Project008.closed r
  · exact Project009.closed r

theorem rejected05 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 5)).det = 0) :
    Has 5 s r := by
  revert hz
  fin_cases s
  · exact Project010.closed r
  · exact Project011.closed r

theorem rejected06 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 6)).det = 0) :
    Has 6 s r := by
  revert hz
  fin_cases s
  · exact Project012.closed r
  · exact Project013.closed r

theorem rejected07 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 7)).det = 0) :
    Has 7 s r := by
  revert hz
  fin_cases s
  · exact Project014.closed r
  · exact Project015.closed r

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
