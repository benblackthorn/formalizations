module

public import Cyc22BandEight64FullSignedSplit
import Cyc22BandEight64FullSignedReject00
import Cyc22BandEight64FullSignedReject01
import Cyc22BandEight64FullSignedReject02
import Cyc22BandEight64FullSignedReject03
import Cyc22BandEight64FullSignedReject04
import Cyc22BandEight64FullSignedReject05
import Cyc22BandEight64FullSignedReject06
import Cyc22BandEight64FullSignedReject07
import Cyc22BandEight64FullSignedReject08
import Cyc22BandEight64FullSignedReject09
import Cyc22BandEight64FullSignedReject10
import Cyc22BandEight64FullSignedReject11
import Cyc22BandEight64FullSignedReject12
import Cyc22BandEight64FullSignedReject13
import Cyc22BandEight64FullSignedReject14
import Cyc22BandEight64FullSignedReject15
import Cyc22BandEight64FullSignedReject16
import Cyc22BandEight64FullSignedReject17
import Cyc22BandEight64FullSignedReject18
import Cyc22BandEight64FullSignedReject19
import Cyc22BandEight64FullSignedReject20
import Cyc22BandEight64FullSignedReject21
import Cyc22BandEight64FullSignedReject22
import Cyc22BandEight64FullSignedReject23
import Cyc22BandEight64FullSignedReject24
import Cyc22BandEight64FullSignedReject25
import Cyc22BandEight64FullSignedReject26
import Cyc22BandEight64FullSignedReject27
import Cyc22BandEight64FullSignedReject28
import Cyc22BandEight64FullSignedReject29
import Cyc22BandEight64FullSignedReject30
import Cyc22BandEight64FullSignedReject31
import Cyc22BandEight64FullSignedReject32
import Cyc22BandEight64FullSignedReject33
import Cyc22BandEight64FullSignedReject34
import Cyc22BandEight64FullSignedReject35
import Cyc22BandEight64FullSignedReject36

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

local notation "F₁₁" => ZMod 11

/-- The split field is used in a single direction: if the original
ordered determinant vanishes then its joint address is on the list. -/
theorem address_of_zero {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11)
    (k : Fin 37) (r : Fin 462)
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
  · exact Split35.certified_address r h
  · exact Split36.certified_address r h

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
