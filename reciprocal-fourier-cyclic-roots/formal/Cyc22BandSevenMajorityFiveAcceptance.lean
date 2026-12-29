module

public import Cyc22BandSevenMajorityFiveAddress
import Cyc22BandSevenMajorityFiveAccept00
import Cyc22BandSevenMajorityFiveAccept01
import Cyc22BandSevenMajorityFiveAccept02
import Cyc22BandSevenMajorityFiveAccept03
import Cyc22BandSevenMajorityFiveAccept04
import Cyc22BandSevenMajorityFiveAccept05
import Cyc22BandSevenMajorityFiveAccept06
import Cyc22BandSevenMajorityFiveAccept07
import Cyc22BandSevenMajorityFiveAccept08
import Cyc22BandSevenMajorityFiveAccept09
import Cyc22BandSevenMajorityFiveAccept10
import Cyc22BandSevenMajorityFiveAccept11
import Cyc22BandSevenMajorityFiveAccept12
import Cyc22BandSevenMajorityFiveAccept13
import Cyc22BandSevenMajorityFiveAccept14
import Cyc22BandSevenMajorityFiveAccept15
import Cyc22BandSevenMajorityFiveAccept16
import Cyc22BandSevenMajorityFiveAccept17
import Cyc22BandSevenMajorityFiveAccept18
import Cyc22BandSevenMajorityFiveAccept19
import Cyc22BandSevenMajorityFiveAccept20
import Cyc22BandSevenMajorityFiveAccept21
import Cyc22BandSevenMajorityFiveAccept22
import Cyc22BandSevenMajorityFiveAccept23
import Cyc22BandSevenMajorityFiveAccept24
import Cyc22BandSevenMajorityFiveAccept25
import Cyc22BandSevenMajorityFiveAccept26
import Cyc22BandSevenMajorityFiveAccept27
import Cyc22BandSevenMajorityFiveAccept28

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

/-- Every jointly indexed mask admits a nonzero cyclic kernel. -/
theorem accepted {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) (l : Fin 30) :
    (bank ξ (A l) (B l)).det = 0 := by
  fin_cases l
  · exact accept00 hξ
  · exact accept01 hξ
  · exact accept02 hξ
  · exact accept03 hξ
  · exact accept04 hξ
  · exact accept05 hξ
  · exact accept06 hξ
  · exact accept07 hξ
  · exact accept08 hξ
  · exact accept09 hξ
  · exact accept10 hξ
  · exact accept11 hξ
  · exact accept12 hξ
  · exact accept13 hξ
  · exact accept14 hξ
  · exact accept15 hξ
  · exact accept16 hξ
  · exact accept17 hξ
  · exact accept18 hξ
  · exact accept19 hξ
  · exact accept20 hξ
  · exact accept21 hξ
  · exact accept22 hξ
  · exact accept23 hξ
  · exact accept24 hξ
  · exact accept25 hξ
  · exact accept26 hξ
  · exact accept27 hξ
  · exact accept28 hξ
  · exact accept29 hξ

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
