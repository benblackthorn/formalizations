module

public import Cyc22BandEight54Plan
import Cyc22BandEight54Reject080
import Cyc22BandEight54Reject081
import Cyc22BandEight54Reject082
import Cyc22BandEight54Reject083
import Cyc22BandEight54Reject084
import Cyc22BandEight54Reject085
import Cyc22BandEight54Reject086
import Cyc22BandEight54Reject087
import Cyc22BandEight54Reject088
import Cyc22BandEight54Reject089
import Cyc22BandEight54Reject090
import Cyc22BandEight54Reject091
import Cyc22BandEight54Reject092
import Cyc22BandEight54Reject093
import Cyc22BandEight54Reject094
import Cyc22BandEight54Reject095

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

theorem rejected40 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 40)).det = 0) :
    Has 40 s r := by
  revert hz
  fin_cases s
  · exact Project080.closed r
  · exact Project081.closed r

theorem rejected41 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 41)).det = 0) :
    Has 41 s r := by
  revert hz
  fin_cases s
  · exact Project082.closed r
  · exact Project083.closed r

theorem rejected42 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 42)).det = 0) :
    Has 42 s r := by
  revert hz
  fin_cases s
  · exact Project084.closed r
  · exact Project085.closed r

theorem rejected43 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 43)).det = 0) :
    Has 43 s r := by
  revert hz
  fin_cases s
  · exact Project086.closed r
  · exact Project087.closed r

theorem rejected44 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 44)).det = 0) :
    Has 44 s r := by
  revert hz
  fin_cases s
  · exact Project088.closed r
  · exact Project089.closed r

theorem rejected45 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 45)).det = 0) :
    Has 45 s r := by
  revert hz
  fin_cases s
  · exact Project090.closed r
  · exact Project091.closed r

theorem rejected46 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 46)).det = 0) :
    Has 46 s r := by
  revert hz
  fin_cases s
  · exact Project092.closed r
  · exact Project093.closed r

theorem rejected47 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 47)).det = 0) :
    Has 47 s r := by
  revert hz
  fin_cases s
  · exact Project094.closed r
  · exact Project095.closed r

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
