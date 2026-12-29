module

public import BHP3GridColor

public section

/- Full representation of the simultaneous commutant, not just
an abstract lower bound from the listed directions. -/
namespace BHP3Rect.Paired
open Spectrum.Listed

/-- Common commutant as the intersection of two endomorphism spaces. -/
@[expose] def jointSpace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : V →ₗ[ℂ] V) : Submodule ℂ (V →ₗ[ℂ] V) := endSpace A ⊓ endSpace B

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

/-- Common commutant of the centered actions with frequency multipliers one and three. -/
@[expose] noncomputable def inside : Submodule ℂ (Vec →ₗ[ℂ] Vec) :=
  jointSpace (letter (phase ζ hζ) (10 : ℂ)⁻¹ 1) (letter (phase ζ hζ) (10 : ℂ)⁻¹ 3)

theorem complete (T : Vec →ₗ[ℂ] Vec) :
    T ∈ inside ζ hζ ↔ ∃ z : Paint, T = coded (phase ζ hζ) (addColor z) := by
  have hn : (phase ζ hζ).val 1 ≠ 1 := (guards hζ).1
  have hb : 10 * (10 : ℂ)⁻¹ = 1 := (guards hζ).2.1
  constructor
  · intro h
    obtain ⟨x,hx⟩ := (primary_range ζ hζ T).mp h.1
    have h₂ : T ∈ endSpace (letter (phase ζ hζ) (10 : ℂ)⁻¹ 3) := h.2
    rw [hx,second_iff hn hb] at h₂
    exact ⟨prune x, by rw [color_prune h₂,hx]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨(primaryChart ζ hζ (addColor z)).property,
      (second_iff hn hb _).mpr (color_scalar z)⟩

end BHP3Rect.Paired
