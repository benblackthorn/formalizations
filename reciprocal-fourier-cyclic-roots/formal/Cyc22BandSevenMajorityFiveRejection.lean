module

public import Cyc22BandSevenMajorityFiveSplit
import Cyc22BandSevenMajorityFiveReject00
import Cyc22BandSevenMajorityFiveReject01
import Cyc22BandSevenMajorityFiveReject02
import Cyc22BandSevenMajorityFiveReject03
import Cyc22BandSevenMajorityFiveReject04
import Cyc22BandSevenMajorityFiveReject05
import Cyc22BandSevenMajorityFiveReject06
import Cyc22BandSevenMajorityFiveReject07
import Cyc22BandSevenMajorityFiveReject08
import Cyc22BandSevenMajorityFiveReject09
import Cyc22BandSevenMajorityFiveReject10
import Cyc22BandSevenMajorityFiveReject11
import Cyc22BandSevenMajorityFiveReject12
import Cyc22BandSevenMajorityFiveReject13
import Cyc22BandSevenMajorityFiveReject14
import Cyc22BandSevenMajorityFiveReject15
import Cyc22BandSevenMajorityFiveReject16
import Cyc22BandSevenMajorityFiveReject17
import Cyc22BandSevenMajorityFiveReject18
import Cyc22BandSevenMajorityFiveReject19
import Cyc22BandSevenMajorityFiveReject20
import Cyc22BandSevenMajorityFiveReject21
import Cyc22BandSevenMajorityFiveReject22
import Cyc22BandSevenMajorityFiveReject23
import Cyc22BandSevenMajorityFiveReject24
import Cyc22BandSevenMajorityFiveReject25
import Cyc22BandSevenMajorityFiveReject26
import Cyc22BandSevenMajorityFiveReject27
import Cyc22BandSevenMajorityFiveReject28
import Cyc22BandSevenMajorityFiveReject29
import Cyc22BandSevenMajorityFiveReject30
import Cyc22BandSevenMajorityFiveReject31
import Cyc22BandSevenMajorityFiveReject32
import Cyc22BandSevenMajorityFiveReject33
import Cyc22BandSevenMajorityFiveReject34

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

/-- Reject all but joint addresses; use actual cyclic kernels for the converse. -/
theorem address_of_zero {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11)
    (k : Fin 35) (r : Fin 462)
    (hz : (bank ξ (rowExponents r) (columns k)).det = 0) :
    Has k r := by
  have h := split30097_zero hξ _ _ hz
  fin_cases k
  · exact Split00.certified_address r h
  · exact Split01.certified_address r h
  · exact Split02.certified_address r h
  · exact Split03.certified_address r h
  · exact Split04.certified_address r h
  · exact Split05.certified_address r h
  · exact Split06.certified_address r h
  · exact Split07.certified_address r h
  · exact Split08.certified_address r h
  · exact Split09.certified_address r h
  · exact Split10.certified_address r h
  · exact Split11.certified_address r h
  · exact Split12.certified_address r h
  · exact Split13.certified_address r h
  · exact Split14.certified_address r h
  · exact Split15.certified_address r h
  · exact Split16.certified_address r h
  · exact Split17.certified_address r h
  · exact Split18.certified_address r h
  · exact Split19.certified_address r h
  · exact Split20.certified_address r h
  · exact Split21.certified_address r h
  · exact Split22.certified_address r h
  · exact Split23.certified_address r h
  · exact Split24.certified_address r h
  · exact Split25.certified_address r h
  · exact Split26.certified_address r h
  · exact Split27.certified_address r h
  · exact Split28.certified_address r h
  · exact Split29.certified_address r h
  · exact Split30.certified_address r h
  · exact Split31.certified_address r h
  · exact Split32.certified_address r h
  · exact Split33.certified_address r h
  · exact Split34.certified_address r h

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
