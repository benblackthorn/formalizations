module

public import BHP3OrderedDefects
public import BHC5BalanceTensor
public import BHC5RationalRows

import BHC5RealRows
import BHT1GaugeCut

public section

/-! Recognition of the printed order-25 pair on one labelled input.
No particular seed, phase table, or powered product is assumed here. -/
noncomputable section
open BHP3Rect Butson.SheetMeasure Butson.LinearDephase
namespace Butson.PrescribedFixture

variable {I : Type} [Fintype I] [DecidableEq I] {ξ : ℂ}

theorem original_iff (hz : IsPrimitiveRoot ξ 5)
    (H : Matrix I I ℂ) (hh : ∀ i j, H i j ^ 5 = 1)
    (hb : Physical.Balanced H) (h25 : Fintype.card I = 25) (a : I) :
    Numbered.defects H a = (64, 40) ↔
      Module.finrank ℂ (Numbered.rows (RingHom.id ℂ) H) = 113 ∧
      Module.finrank ℂ (Cyclo.stack 5 H) = 89 := by
  have hr : Module.finrank ℝ (Numbered.rows Complex.ofRealHom H) =
      2 * Fintype.card I - 1 + (Numbered.defects H a).1 :=
    (tangent_finrank a _
      (Butson.TensorScale.Literal.GaugeCut.gauge_in hb Complex.ofRealHom)).1
  have hs : Module.finrank ℚ (Numbered.rows (Rat.castHom ℂ) H) =
      2 * Fintype.card I - 1 + (Numbered.defects H a).2 :=
    (tangent_finrank a _
      (Butson.TensorScale.Literal.GaugeCut.gauge_in hb (Rat.castHom ℂ))).1
  rw [h25, Cyclo.real_dimension H] at hr
  rw [h25, Cyclo.rational_dimension hz H hh] at hs
  rw [hr, hs]
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl⟩
  · rintro ⟨r, s⟩
    apply Prod.ext
    · exact Nat.add_left_cancel (show 49 + (Numbered.defects H a).1 = 49 + 64 from r)
    · exact Nat.add_left_cancel (show 49 + (Numbered.defects H a).2 = 49 + 40 from s)

end Butson.PrescribedFixture
end
