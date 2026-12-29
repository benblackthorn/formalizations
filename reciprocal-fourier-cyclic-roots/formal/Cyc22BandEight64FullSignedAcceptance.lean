module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedBank
public import Mathlib.LinearAlgebra.Matrix.Rank
import Cyc22BandEight64FullSignedAccept00
import Cyc22BandEight64FullSignedAccept01
import Cyc22BandEight64FullSignedAccept02
import Cyc22BandEight64FullSignedAccept03
import Cyc22BandEight64FullSignedAccept04
import Cyc22BandEight64FullSignedAccept05
import Cyc22BandEight64FullSignedAccept06
import Cyc22BandEight64FullSignedAccept07
import Cyc22BandEight64FullSignedAccept08
import Cyc22BandEight64FullSignedAccept09
import Cyc22BandEight64FullSignedAccept10
import Cyc22BandEight64FullSignedAccept11
import Cyc22BandEight64FullSignedAccept12
import Cyc22BandEight64FullSignedAccept13
import Cyc22BandEight64FullSignedAccept14
import Cyc22BandEight64FullSignedAccept15
import Cyc22BandEight64FullSignedAccept16
import Cyc22BandEight64FullSignedAccept17
import Cyc22BandEight64FullSignedAccept18
import Cyc22BandEight64FullSignedAccept19
import Cyc22BandEight64FullSignedAccept20
import Cyc22BandEight64FullSignedAccept21
import Cyc22BandEight64FullSignedAccept22
import Cyc22BandEight64FullSignedAccept23
import Cyc22BandEight64FullSignedAccept24
import Cyc22BandEight64FullSignedAccept25
import Cyc22BandEight64FullSignedAccept26
import Cyc22BandEight64FullSignedAccept27
import Cyc22BandEight64FullSignedAccept28
import Cyc22BandEight64FullSignedAccept29
import Cyc22BandEight64FullSignedAccept30
import Cyc22BandEight64FullSignedAccept31
import Cyc22BandEight64FullSignedAccept32
import Cyc22BandEight64FullSignedAccept33
import Cyc22BandEight64FullSignedAccept34
import Cyc22BandEight64FullSignedAccept36
import Cyc22BandEight64FullSignedAccept37
import Cyc22BandEight64FullSignedAccept38
import Cyc22BandEight64FullSignedAccept39
import Cyc22BandEight64FullSignedAccept40
import Cyc22BandEight64FullSignedAccept41
import Cyc22BandEight64FullSignedAccept42
import Cyc22BandEight64FullSignedAccept43
import Cyc22BandEight64FullSignedAccept44
import Cyc22BandEight64FullSignedAccept45
import Cyc22BandEight64FullSignedAccept46
import Cyc22BandEight64FullSignedAccept47
import Cyc22BandEight64FullSignedAccept48
import Cyc22BandEight64FullSignedAccept49
import Cyc22BandEight64FullSignedAccept50
import Cyc22BandEight64FullSignedAccept51
import Cyc22BandEight64FullSignedAccept52
import Cyc22BandEight64FullSignedAccept53
import Cyc22BandEight64FullSignedAccept54
import Cyc22BandEight64FullSignedAccept55
import Cyc22BandEight64FullSignedAccept56
import Cyc22BandEight64FullSignedAccept57
import Cyc22BandEight64FullSignedAccept58
import Cyc22BandEight64FullSignedAccept59
import Cyc22BandEight64FullSignedAccept60
import Cyc22BandEight64FullSignedAccept61
import Cyc22BandEight64FullSignedAccept62
import Cyc22BandEight64FullSignedAccept63
import Cyc22BandEight64FullSignedAccept64
import Cyc22BandEight64FullSignedAccept65
import Cyc22BandEight64FullSignedAccept66

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

/-- Every retained *joint* address has a cyclic certificate and a
nonvanishing seven-minor at every primitive eleventh root. This is
only the acceptance direction, not a claim of completeness. -/
theorem accepted {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) (l : Fin 67) :
    (bank ξ (A l) (B l)).det = 0 ∧ 7 ≤ (bank ξ (A l) (B l)).rank := by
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
  · exact accept30 hξ
  · exact accept31 hξ
  · exact accept32 hξ
  · exact accept33 hξ
  · exact accept34 hξ
  · exact accept35 hξ
  · exact accept36 hξ
  · exact accept37 hξ
  · exact accept38 hξ
  · exact accept39 hξ
  · exact accept40 hξ
  · exact accept41 hξ
  · exact accept42 hξ
  · exact accept43 hξ
  · exact accept44 hξ
  · exact accept45 hξ
  · exact accept46 hξ
  · exact accept47 hξ
  · exact accept48 hξ
  · exact accept49 hξ
  · exact accept50 hξ
  · exact accept51 hξ
  · exact accept52 hξ
  · exact accept53 hξ
  · exact accept54 hξ
  · exact accept55 hξ
  · exact accept56 hξ
  · exact accept57 hξ
  · exact accept58 hξ
  · exact accept59 hξ
  · exact accept60 hξ
  · exact accept61 hξ
  · exact accept62 hξ
  · exact accept63 hξ
  · exact accept64 hξ
  · exact accept65 hξ
  · exact accept66 hξ

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
