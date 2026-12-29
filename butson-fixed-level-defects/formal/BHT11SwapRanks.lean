module

public import BHT11ShiftSwap
public import BHP3OrderedDefects
public import BHC5RationalRows

import BHT11SwapEquivalence
import BHT11SwapLayers
import BHT11SwapSingle
import BHT11SwapAll
import BHT11ShiftTowerBare
import BHT11OriginalAnchor
import BHT11ShiftGram
import BHC5RealRows

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/-! Read both certified component counts on the SAME reconstructed
array. The ordered full ranks come before the common gauge removal. -/
open Butson.SheetMeasure
namespace Butson.ShiftChart.Swap

variable {ξ : ℂ}

theorem real_full (hz : IsPrimitiveRoot ξ 5) :
    Module.finrank ℝ (BHP3Rect.Numbered.rows Complex.ofRealHom (matrix ξ)) = 113 :=
  (Tower.real_seed hz perm zeroD).symm.trans
    ((Graph.rank_sum hz Graph.match_single Graph.One.cert).trans Graph.One.label_count)

theorem rational_full (hz : IsPrimitiveRoot ξ 5) :
    Module.finrank ℚ (BHP3Rect.Numbered.rows (Rat.castHom ℂ) (matrix ξ)) = 89 :=
  (Tower.rational_seed hz perm zeroD).symm.trans
    ((Graph.rank_sum hz Graph.match_all Graph.All.certificate).trans Graph.All.card_label)

theorem complex_pair (hz : IsPrimitiveRoot ξ 5) :
    Module.finrank ℂ (BHP3Rect.Numbered.rows (RingHom.id ℂ) (matrix ξ)) = 113 ∧
      Module.finrank ℂ (Cyclo.stack 5 (matrix ξ)) = 89 :=
  ⟨(Cyclo.real_dimension (matrix ξ)).symm.trans (real_full hz),
    (Cyclo.rational_dimension hz (matrix ξ) (entries hz perm zeroD)).symm.trans
      (rational_full hz)⟩

theorem anchored (hz : IsPrimitiveRoot ξ 5) (a : Axis) :
    BHP3Rect.Numbered.defects (matrix ξ) a = (64, 40) :=
  (PrescribedFixture.original_iff hz (matrix ξ) (entries hz perm zeroD)
    (balanced hz perm zeroD) order a).mpr (complex_pair hz)

end Butson.ShiftChart.Swap
