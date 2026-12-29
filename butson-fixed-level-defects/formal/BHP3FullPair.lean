module

public import BHP3FullPrimary

public section

/- A proof in the same coordinates as no_mixing. An unrestricted
gauge block and only the 97 centered colors remain. -/
namespace BHP3Rect.Full
open Spectrum.Listed Paired

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

/-- Common commutant of the two full block actions with frequency multipliers one and three. -/
@[expose] noncomputable def innerPair : Submodule ℂ (Screen →ₗ[ℂ] Screen) :=
  jointSpace (chart ζ hζ 1) (chart ζ hζ 3)

theorem pair_blocks (T : Screen →ₗ[ℂ] Screen) :
    T ∈ innerPair ζ hζ ↔ ∃ (D : Panel) (z : Paint),
      T = board D (coded (phase ζ hζ) (addColor z)) := by
  constructor
  · intro h
    obtain ⟨D,U,hu,rfl⟩ := (no_mixing ζ hζ T).mp h.1
    have hv : U ∈ endSpace (letter (phase ζ hζ) (10 : ℂ)⁻¹ 3) :=
      (board_commutes _ D U).mp h.2
    obtain ⟨z,hz⟩ := (Paired.complete ζ hζ U).mp ⟨hu,hv⟩
    exact ⟨D,z,congrArg (board D) hz⟩
  · rintro ⟨D,z,rfl⟩
    have k := (Paired.complete ζ hζ _).mpr ⟨z,rfl⟩
    exact ⟨(board_commutes _ D _).mpr k.1,(board_commutes _ D _).mpr k.2⟩

theorem full_action (T : Screen →ₗ[ℂ] Screen) :
    T ∈ innerPair ζ hζ ↔ ∀ v : F, v ≠ 0 → T ∈ endSpace (chart ζ hζ v) := by
  constructor
  · intro h v _
    obtain ⟨D,z,rfl⟩ := (pair_blocks ζ hζ T).mp h
    exact (board_commutes _ D _).mpr (all_blocks (phase ζ hζ) (10 : ℂ)⁻¹ v z)
  · intro h
    exact ⟨h 1 (by decide),h 3 (by decide)⟩

/-- Assemble the two-operator commutant from gauge entries and scalar block parameters. -/
noncomputable def both : Canvas Color →ₗ[ℂ] innerPair ζ hζ where
  toFun x := ⟨bindBlocks ((coded (phase ζ hζ)).comp addColor) x,
    (pair_blocks ζ hζ _).mpr ⟨face x,innerPart x,rfl⟩⟩
  map_add' x y := Subtype.ext (map_add (bindBlocks ((coded (phase ζ hζ)).comp addColor)) x y)
  map_smul' c x := Subtype.ext (map_smul (bindBlocks ((coded (phase ζ hζ)).comp addColor)) c x)

theorem both_bijective : Function.Bijective (both ζ hζ) := by
  constructor
  · intro x y h
    have hn : (phase ζ hζ).val 1 ≠ 1 := (guards hζ).1
    have hi : Function.Injective ((coded (phase ζ hζ)).comp addColor) := by
      intro z t e
      have hzt : addColor z = addColor t := coded_injective hn e
      exact (prune_color z).symm.trans ((congrArg prune hzt).trans (prune_color t))
    exact bind_injective hi (congrArg Subtype.val h)
  · intro T
    obtain ⟨D,z,e⟩ := (pair_blocks ζ hζ _).mp T.property
    exact ⟨arrange D z,Subtype.ext e.symm⟩

theorem pair_dimension : Module.finrank ℂ (innerPair ζ hζ) = 458 := by
  have e := reciprocal (V := Canvas Color) (U := ↥(innerPair ζ hζ))
    (both ζ hζ) (both_bijective ζ hζ).1 (both_bijective ζ hζ).2
  rw [← e.finrank_eq, canvas_dim, color_card]

end BHP3Rect.Full
