module

public import Cyc22BandEight54Plan
import Cyc22BandEight54Reject176
import Cyc22BandEight54Reject177
import Cyc22BandEight54Reject178
import Cyc22BandEight54Reject179
import Cyc22BandEight54Reject180
import Cyc22BandEight54Reject181
import Cyc22BandEight54Reject182
import Cyc22BandEight54Reject183
import Cyc22BandEight54Reject184
import Cyc22BandEight54Reject185
import Cyc22BandEight54Reject186
import Cyc22BandEight54Reject187
import Cyc22BandEight54Reject188
import Cyc22BandEight54Reject189
import Cyc22BandEight54Reject190
import Cyc22BandEight54Reject191

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

theorem rejected88 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 88)).det = 0) :
    Has 88 s r := by
  revert hz
  fin_cases s
  · exact Project176.closed r
  · exact Project177.closed r

theorem rejected89 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 89)).det = 0) :
    Has 89 s r := by
  revert hz
  fin_cases s
  · exact Project178.closed r
  · exact Project179.closed r

theorem rejected90 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 90)).det = 0) :
    Has 90 s r := by
  revert hz
  fin_cases s
  · exact Project180.closed r
  · exact Project181.closed r

theorem rejected91 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 91)).det = 0) :
    Has 91 s r := by
  revert hz
  fin_cases s
  · exact Project182.closed r
  · exact Project183.closed r

theorem rejected92 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 92)).det = 0) :
    Has 92 s r := by
  revert hz
  fin_cases s
  · exact Project184.closed r
  · exact Project185.closed r

theorem rejected93 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 93)).det = 0) :
    Has 93 s r := by
  revert hz
  fin_cases s
  · exact Project186.closed r
  · exact Project187.closed r

theorem rejected94 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 94)).det = 0) :
    Has 94 s r := by
  revert hz
  fin_cases s
  · exact Project188.closed r
  · exact Project189.closed r

theorem rejected95 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 95)).det = 0) :
    Has 95 s r := by
  revert hz
  fin_cases s
  · exact Project190.closed r
  · exact Project191.closed r

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
