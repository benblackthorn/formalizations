module

public import Cyc22BandEight54Plan
import Cyc22BandEight54Rejections00
import Cyc22BandEight54Rejections01
import Cyc22BandEight54Rejections02
import Cyc22BandEight54Rejections03
import Cyc22BandEight54Rejections04
import Cyc22BandEight54Rejections05
import Cyc22BandEight54Rejections06
import Cyc22BandEight54Rejections07
import Cyc22BandEight54Rejections08
import Cyc22BandEight54Rejections09
import Cyc22BandEight54Rejections10
import Cyc22BandEight54Rejections11

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

theorem rejected (c : Fin 96) (s : Fin 2) (r : Fin 462)
    (hz : (bank (88737 : R₉) (rows s r) (columns c)).det = 0) :
    Has c s r := by
  revert hz
  fin_cases c
  · exact rejected00 s r
  · exact rejected01 s r
  · exact rejected02 s r
  · exact rejected03 s r
  · exact rejected04 s r
  · exact rejected05 s r
  · exact rejected06 s r
  · exact rejected07 s r
  · exact rejected08 s r
  · exact rejected09 s r
  · exact rejected10 s r
  · exact rejected11 s r
  · exact rejected12 s r
  · exact rejected13 s r
  · exact rejected14 s r
  · exact rejected15 s r
  · exact rejected16 s r
  · exact rejected17 s r
  · exact rejected18 s r
  · exact rejected19 s r
  · exact rejected20 s r
  · exact rejected21 s r
  · exact rejected22 s r
  · exact rejected23 s r
  · exact rejected24 s r
  · exact rejected25 s r
  · exact rejected26 s r
  · exact rejected27 s r
  · exact rejected28 s r
  · exact rejected29 s r
  · exact rejected30 s r
  · exact rejected31 s r
  · exact rejected32 s r
  · exact rejected33 s r
  · exact rejected34 s r
  · exact rejected35 s r
  · exact rejected36 s r
  · exact rejected37 s r
  · exact rejected38 s r
  · exact rejected39 s r
  · exact rejected40 s r
  · exact rejected41 s r
  · exact rejected42 s r
  · exact rejected43 s r
  · exact rejected44 s r
  · exact rejected45 s r
  · exact rejected46 s r
  · exact rejected47 s r
  · exact rejected48 s r
  · exact rejected49 s r
  · exact rejected50 s r
  · exact rejected51 s r
  · exact rejected52 s r
  · exact rejected53 s r
  · exact rejected54 s r
  · exact rejected55 s r
  · exact rejected56 s r
  · exact rejected57 s r
  · exact rejected58 s r
  · exact rejected59 s r
  · exact rejected60 s r
  · exact rejected61 s r
  · exact rejected62 s r
  · exact rejected63 s r
  · exact rejected64 s r
  · exact rejected65 s r
  · exact rejected66 s r
  · exact rejected67 s r
  · exact rejected68 s r
  · exact rejected69 s r
  · exact rejected70 s r
  · exact rejected71 s r
  · exact rejected72 s r
  · exact rejected73 s r
  · exact rejected74 s r
  · exact rejected75 s r
  · exact rejected76 s r
  · exact rejected77 s r
  · exact rejected78 s r
  · exact rejected79 s r
  · exact rejected80 s r
  · exact rejected81 s r
  · exact rejected82 s r
  · exact rejected83 s r
  · exact rejected84 s r
  · exact rejected85 s r
  · exact rejected86 s r
  · exact rejected87 s r
  · exact rejected88 s r
  · exact rejected89 s r
  · exact rejected90 s r
  · exact rejected91 s r
  · exact rejected92 s r
  · exact rejected93 s r
  · exact rejected94 s r
  · exact rejected95 s r

/-- The finite argument is strictly one-way. Complex acceptance is
proved independently, never inferred from a zero modular determinant. -/
theorem address_needed {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11)
    (c : Fin 96) (s : Fin 2) (r : Fin 462)
    (hz : (bank ξ (rows s r) (columns c)).det = 0) :
    Has c s r :=
  rejected c s r (split99991_zero hξ _ _ hz)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
