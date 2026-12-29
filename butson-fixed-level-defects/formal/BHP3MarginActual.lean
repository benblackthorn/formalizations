module

public import BHP3MarginDimension
-- BHP3DiagonalActual enters through BHP3MarginSlots → BHP3CenterConjugate.
public import BHP3LiteralGauge

public section

/- The actual B₁ on Site. Column covectors and row covectors
come from the printed exponent matrix, not from the spectrum. -/
namespace BHP3Rect.Spectrum.Listed
open BHP3Rect.Gauss

theorem literal_margins (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    margins * literal (Integral.powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 1 = margins :=
  fixed_margins (literal_symmetric _ _ _) (Butson.SheetMeasure.literal_fixes_rows ζ hζ)
    (Butson.SheetMeasure.literal_fixes_columns ζ hζ)

theorem literal_centered_dimension (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    Module.finrank ℂ centered = 81 ∧
      Module.finrank ℂ (endSpace (restrictW
        (literal (Integral.powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 1)
        (literal_margins ζ hζ))) = 257 := by
  obtain ⟨R,S,hR,hS,law,hi,hg,_⟩ := separated ζ hζ
  exact centered_dimension_of (literal_margins ζ hζ)
    (actual_display hζ hR hS law) hg hi

end BHP3Rect.Spectrum.Listed
