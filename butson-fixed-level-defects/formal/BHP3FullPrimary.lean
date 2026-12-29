module

public import BHP3FullCoding

public section

/- Saturation in the full space. This is where mixing between
the gauge and centered summands is actually excluded. -/
namespace BHP3Rect.Full
open Spectrum.Listed Paired

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

/-- Assemble the single-operator commutant from gauge entries and polynomial block parameters. -/
noncomputable def primaryMap : Canvas Marks →ₗ[ℂ] endSpace (chart ζ hζ 1) where
  toFun x := ⟨bindBlocks (coded (phase ζ hζ)) x,
    (board_commutes (letter (phase ζ hζ) (10 : ℂ)⁻¹ 1)
      (face x) (coded (phase ζ hζ) (innerPart x))).mpr (primaryChart ζ hζ (innerPart x)).property⟩
  map_add' x y := Subtype.ext (map_add (bindBlocks (coded (phase ζ hζ))) x y)
  map_smul' c x := Subtype.ext (map_smul (bindBlocks (coded (phase ζ hζ))) c x)

theorem first_injective : Function.Injective (primaryMap ζ hζ) := by
  have hn : (phase ζ hζ).val 1 ≠ 1 := (guards hζ).1
  intro x y h
  exact bind_injective (coded_injective hn) (congrArg Subtype.val h)

theorem first_surjective : Function.Surjective (primaryMap ζ hζ) := by
  have hm : Module.finrank ℂ (Canvas Marks) = 618 := by
    rw [canvas_dim, marks_card]
  exact onto_by_count (V := Canvas Marks) (U := ↥(endSpace (chart ζ hζ 1))) (n := 617)
    (primaryMap ζ hζ) (first_injective ζ hζ) hm (chart_dimension ζ hζ)

theorem no_mixing (T : Screen →ₗ[ℂ] Screen) :
    T ∈ endSpace (chart ζ hζ 1) ↔ ∃ (D : Panel) (U : RowMap),
      U ∈ endSpace (letter (phase ζ hζ) (10 : ℂ)⁻¹ 1) ∧ T = board D U := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := first_surjective ζ hζ ⟨T,h⟩
    exact ⟨face x,coded (phase ζ hζ) (innerPart x),
      (primaryChart ζ hζ (innerPart x)).property,(congrArg Subtype.val hx).symm⟩
  · rintro ⟨D,U,h,rfl⟩
    exact (board_commutes _ D U).mpr h

end BHP3Rect.Full
