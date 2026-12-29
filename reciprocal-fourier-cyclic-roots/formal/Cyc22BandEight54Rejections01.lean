module

public import Cyc22BandEight54Plan
import Cyc22BandEight54Reject016
import Cyc22BandEight54Reject017
import Cyc22BandEight54Reject018
import Cyc22BandEight54Reject019
import Cyc22BandEight54Reject020
import Cyc22BandEight54Reject021
import Cyc22BandEight54Reject022
import Cyc22BandEight54Reject023
import Cyc22BandEight54Reject024
import Cyc22BandEight54Reject025
import Cyc22BandEight54Reject026
import Cyc22BandEight54Reject027
import Cyc22BandEight54Reject028
import Cyc22BandEight54Reject029
import Cyc22BandEight54Reject030
import Cyc22BandEight54Reject031

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

theorem rejected08 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 8)).det = 0) :
    Has 8 s r := by
  revert hz
  fin_cases s
  · exact Project016.closed r
  · exact Project017.closed r

theorem rejected09 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 9)).det = 0) :
    Has 9 s r := by
  revert hz
  fin_cases s
  · exact Project018.closed r
  · exact Project019.closed r

theorem rejected10 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 10)).det = 0) :
    Has 10 s r := by
  revert hz
  fin_cases s
  · exact Project020.closed r
  · exact Project021.closed r

theorem rejected11 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 11)).det = 0) :
    Has 11 s r := by
  revert hz
  fin_cases s
  · exact Project022.closed r
  · exact Project023.closed r

theorem rejected12 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 12)).det = 0) :
    Has 12 s r := by
  revert hz
  fin_cases s
  · exact Project024.closed r
  · exact Project025.closed r

theorem rejected13 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 13)).det = 0) :
    Has 13 s r := by
  revert hz
  fin_cases s
  · exact Project026.closed r
  · exact Project027.closed r

theorem rejected14 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 14)).det = 0) :
    Has 14 s r := by
  revert hz
  fin_cases s
  · exact Project028.closed r
  · exact Project029.closed r

theorem rejected15 (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns 15)).det = 0) :
    Has 15 s r := by
  revert hz
  fin_cases s
  · exact Project030.closed r
  · exact Project031.closed r

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
