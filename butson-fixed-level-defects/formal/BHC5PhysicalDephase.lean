module

public import BHC5FullDefects
public import BHP3OrderedDefects

import BHT1GaugeCut

public section

/-! Full minus exactly one common row/column gauge on the same I.
The chosen physical anchor is arbitrary and shared by both fields. -/

noncomputable section
open BHP3Rect
namespace Butson.SheetMeasure.Physical

theorem word_card (q r : ℕ) [NeZero q] :
    (Fintype.card (Word q r) : ℝ) = (10 * (q : ℝ)) ^ r := by
  change (Fintype.card (Fin r → (Bool × ZMod 5) × ZMod q) : ℝ) = _
  norm_num [Fintype.card_fun, Fintype.card_prod, ZMod.card]

end Butson.SheetMeasure.Physical

namespace Butson.SheetMeasure.LocalVolume.Hilbert

theorem actual_defects (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)
    {q : ℕ} [NeZero q] {ξ : ℂ} (hz : IsPrimitiveRoot ξ q) (h : 5 ∣ q)
    (r : ℕ) (a : Physical.Word q r) :
    ((Numbered.defects (input ζ hζ q ξ r) a).1 : ℝ) =
        primed q (liftedSize (first ζ hζ q) (letters hz)) r ∧
    ((Numbered.defects (input ζ hζ q ξ r) a).2 : ℝ) =
        primed q (liftedSize (joint ζ hζ h) (letters hz)) r := by
  have ok : Physical.Balanced (input ζ hζ q ξ r) := Physical.tower_balanced hζ hz h r
  have e := Butson.TensorScale.Literal.GaugeCut.remove ok Complex.ofRealHom a
  have f := Butson.TensorScale.Literal.GaugeCut.remove ok (Rat.castHom ℂ) a
  rw [real_full ζ hζ hz h r, Physical.word_card] at e
  rw [rational_full ζ hζ hz h r, Physical.word_card] at f
  exact ⟨e, f⟩

end Butson.SheetMeasure.LocalVolume.Hilbert
end
