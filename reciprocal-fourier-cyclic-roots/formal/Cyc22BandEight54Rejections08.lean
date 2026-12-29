module

public import Cyc22BandEight54Plan
import Cyc22BandEight54Reject128
import Cyc22BandEight54Reject129
import Cyc22BandEight54Reject130
import Cyc22BandEight54Reject131
import Cyc22BandEight54Reject132
import Cyc22BandEight54Reject133
import Cyc22BandEight54Reject134
import Cyc22BandEight54Reject135
import Cyc22BandEight54Reject136
import Cyc22BandEight54Reject137
import Cyc22BandEight54Reject138
import Cyc22BandEight54Reject139
import Cyc22BandEight54Reject140
import Cyc22BandEight54Reject141
import Cyc22BandEight54Reject142
import Cyc22BandEight54Reject143

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

theorem rejected64 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 64)).det = 0) :
    Has 64 s r := by
  revert hz
  fin_cases s
  · exact Project128.closed r
  · exact Project129.closed r

theorem rejected65 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 65)).det = 0) :
    Has 65 s r := by
  revert hz
  fin_cases s
  · exact Project130.closed r
  · exact Project131.closed r

theorem rejected66 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 66)).det = 0) :
    Has 66 s r := by
  revert hz
  fin_cases s
  · exact Project132.closed r
  · exact Project133.closed r

theorem rejected67 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 67)).det = 0) :
    Has 67 s r := by
  revert hz
  fin_cases s
  · exact Project134.closed r
  · exact Project135.closed r

theorem rejected68 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 68)).det = 0) :
    Has 68 s r := by
  revert hz
  fin_cases s
  · exact Project136.closed r
  · exact Project137.closed r

theorem rejected69 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 69)).det = 0) :
    Has 69 s r := by
  revert hz
  fin_cases s
  · exact Project138.closed r
  · exact Project139.closed r

theorem rejected70 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 70)).det = 0) :
    Has 70 s r := by
  revert hz
  fin_cases s
  · exact Project140.closed r
  · exact Project141.closed r

theorem rejected71 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 71)).det = 0) :
    Has 71 s r := by
  revert hz
  fin_cases s
  · exact Project142.closed r
  · exact Project143.closed r

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
