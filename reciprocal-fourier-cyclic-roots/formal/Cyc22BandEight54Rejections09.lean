module

public import Cyc22BandEight54Plan
import Cyc22BandEight54Reject144
import Cyc22BandEight54Reject145
import Cyc22BandEight54Reject146
import Cyc22BandEight54Reject147
import Cyc22BandEight54Reject148
import Cyc22BandEight54Reject149
import Cyc22BandEight54Reject150
import Cyc22BandEight54Reject151
import Cyc22BandEight54Reject152
import Cyc22BandEight54Reject153
import Cyc22BandEight54Reject154
import Cyc22BandEight54Reject155
import Cyc22BandEight54Reject156
import Cyc22BandEight54Reject157
import Cyc22BandEight54Reject158
import Cyc22BandEight54Reject159

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

theorem rejected72 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 72)).det = 0) :
    Has 72 s r := by
  revert hz
  fin_cases s
  · exact Project144.closed r
  · exact Project145.closed r

theorem rejected73 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 73)).det = 0) :
    Has 73 s r := by
  revert hz
  fin_cases s
  · exact Project146.closed r
  · exact Project147.closed r

theorem rejected74 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 74)).det = 0) :
    Has 74 s r := by
  revert hz
  fin_cases s
  · exact Project148.closed r
  · exact Project149.closed r

theorem rejected75 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 75)).det = 0) :
    Has 75 s r := by
  revert hz
  fin_cases s
  · exact Project150.closed r
  · exact Project151.closed r

theorem rejected76 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 76)).det = 0) :
    Has 76 s r := by
  revert hz
  fin_cases s
  · exact Project152.closed r
  · exact Project153.closed r

theorem rejected77 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 77)).det = 0) :
    Has 77 s r := by
  revert hz
  fin_cases s
  · exact Project154.closed r
  · exact Project155.closed r

theorem rejected78 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 78)).det = 0) :
    Has 78 s r := by
  revert hz
  fin_cases s
  · exact Project156.closed r
  · exact Project157.closed r

theorem rejected79 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 79)).det = 0) :
    Has 79 s r := by
  revert hz
  fin_cases s
  · exact Project158.closed r
  · exact Project159.closed r

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
