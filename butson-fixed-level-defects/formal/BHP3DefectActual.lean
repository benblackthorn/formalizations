module

import BHP3StackReal
public import BHP3DefectGauge

public section

/- Ordinary square in the printed orientation. The same primitive
root is used in each factor and a is its first row/column index. -/
namespace BHP3Rect.Stack
open Rows Square Paired Gauss Butson.LinearDephase

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

theorem seed_full :
    Module.finrank ℝ (tangent Complex.ofRealHom (phase ζ hζ) Transport.cell) = 19 ∧
    Module.finrank ℚ (tangent (Rat.castHom ℂ) (phase ζ hζ) Transport.cell) = 19 := by
  rw [real_dimension (seed_balance ζ hζ (by decide)),
      rational_dimension ζ hζ Transport.cell (fun _ hu => seed_balance ζ hζ hu)]
  exact seed_action_dimensions ζ hζ

theorem square_full :
    Module.finrank ℝ (tangent Complex.ofRealHom (phase ζ hζ) ordinary) = 618 ∧
    Module.finrank ℚ (tangent (Rat.castHom ℂ) (phase ζ hζ) ordinary) = 458 := by
  rw [real_dimension (square_balance ζ hζ (by decide)),
      rational_dimension ζ hζ ordinary (fun _ hu => square_balance ζ hζ hu)]
  exact square_dimensions ζ hζ

/-- First row and column of the order-ten seed for computing dephased defects. -/
abbrev origin := Spectrum.Listed.anchor

theorem seed_defects :
    Module.finrank ℝ ↥(tangent Complex.ofRealHom (phase ζ hζ) Transport.cell ⊓
      anchored ℝ origin) = 0 ∧
    Module.finrank ℚ ↥(tangent (Rat.castHom ℂ) (phase ζ hζ) Transport.cell ⊓
      anchored ℚ origin) = 0 := by
  have h := seed_balance ζ hζ ((by decide) : (1 : F) ≠ 0)
  rw [dephase h Complex.ofRealHom,dephase h (Rat.castHom ℂ),
    (seed_full ζ hζ).1,(seed_full ζ hζ).2,show Fintype.card Axis = 10 by decide]
  exact ⟨rfl,rfl⟩

theorem square_defects :
    Module.finrank ℝ ↥(tangent Complex.ofRealHom (phase ζ hζ) ordinary ⊓
      anchored ℝ (origin,origin)) = 419 ∧
    Module.finrank ℚ ↥(tangent (Rat.castHom ℂ) (phase ζ hζ) ordinary ⊓
      anchored ℚ (origin,origin)) = 259 := by
  have h := square_balance ζ hζ ((by decide) : (1 : F) ≠ 0)
  rw [dephase h Complex.ofRealHom,dephase h (Rat.castHom ℂ),
    (square_full ζ hζ).1,(square_full ζ hζ).2,show Fintype.card Site = 100 by decide]
  exact ⟨rfl,rfl⟩

end BHP3Rect.Stack
