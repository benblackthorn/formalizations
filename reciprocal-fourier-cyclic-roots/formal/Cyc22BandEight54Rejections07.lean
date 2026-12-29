module

public import Cyc22BandEight54Plan
import Cyc22BandEight54Reject112
import Cyc22BandEight54Reject113
import Cyc22BandEight54Reject114
import Cyc22BandEight54Reject115
import Cyc22BandEight54Reject116
import Cyc22BandEight54Reject117
import Cyc22BandEight54Reject118
import Cyc22BandEight54Reject119
import Cyc22BandEight54Reject120
import Cyc22BandEight54Reject121
import Cyc22BandEight54Reject122
import Cyc22BandEight54Reject123
import Cyc22BandEight54Reject124
import Cyc22BandEight54Reject125
import Cyc22BandEight54Reject126
import Cyc22BandEight54Reject127

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

theorem rejected56 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 56)).det = 0) :
    Has 56 s r := by
  revert hz
  fin_cases s
  · exact Project112.closed r
  · exact Project113.closed r

theorem rejected57 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 57)).det = 0) :
    Has 57 s r := by
  revert hz
  fin_cases s
  · exact Project114.closed r
  · exact Project115.closed r

theorem rejected58 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 58)).det = 0) :
    Has 58 s r := by
  revert hz
  fin_cases s
  · exact Project116.closed r
  · exact Project117.closed r

theorem rejected59 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 59)).det = 0) :
    Has 59 s r := by
  revert hz
  fin_cases s
  · exact Project118.closed r
  · exact Project119.closed r

theorem rejected60 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 60)).det = 0) :
    Has 60 s r := by
  revert hz
  fin_cases s
  · exact Project120.closed r
  · exact Project121.closed r

theorem rejected61 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 61)).det = 0) :
    Has 61 s r := by
  revert hz
  fin_cases s
  · exact Project122.closed r
  · exact Project123.closed r

theorem rejected62 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 62)).det = 0) :
    Has 62 s r := by
  revert hz
  fin_cases s
  · exact Project124.closed r
  · exact Project125.closed r

theorem rejected63 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 63)).det = 0) :
    Has 63 s r := by
  revert hz
  fin_cases s
  · exact Project126.closed r
  · exact Project127.closed r

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
