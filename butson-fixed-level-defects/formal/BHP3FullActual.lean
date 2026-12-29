module

public import BHP3FullPair

public section

/- Carry the entire family through one change of frame. -/
namespace BHP3Rect.Full
open Gauss Spectrum.Listed Paired

/-- Endomorphisms of the complex arrays on all 100 seed entries. -/
abbrev FullMap := Tape ℂ →ₗ[ℂ] Tape ℂ

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

/-- Common commutant of the physical operators with exponents one and two. -/
noncomputable def physicalPair : Submodule ℂ FullMap :=
  jointSpace (op ζ hζ 1) (op ζ hζ 2)

theorem physical_dimension : Module.finrank ℂ (physicalPair ζ hζ) = 458 := by
  have e := carryJoint (fullFrame ζ hζ)
    (onFrame ζ hζ (one_mul (1 : F))) (onFrame ζ hζ (by decide : (2 : F)*3 = 1))
  exact e.finrank_eq.symm.trans (pair_dimension ζ hζ)

/-- Express a full operator in the coordinates separating gauge and centered directions. -/
private noncomputable def decoded (T : FullMap) : Screen →ₗ[ℂ] Screen :=
  (fullFrame ζ hζ).symm.toLinearMap.comp (T.comp (fullFrame ζ hζ).toLinearMap)

private theorem decoded_iff (T : FullMap) {u v : F} (hu : u*v = 1) :
    T ∈ endSpace (op ζ hζ u) ↔ decoded ζ hζ T ∈ endSpace (chart ζ hζ v) := by
  have h (x : Screen) :
      T (fullFrame ζ hζ x) = fullFrame ζ hζ (decoded ζ hζ T x) :=
    ((fullFrame ζ hζ).apply_symm_apply (T (fullFrame ζ hζ x))).symm
  rw [end_iff,end_iff]
  constructor
  · intro e x
    apply (fullFrame ζ hζ).injective
    rw [← onFrame ζ hζ hu, ← h, ← h, e, onFrame ζ hζ hu]
  · intro e y
    obtain ⟨x,rfl⟩ := (fullFrame ζ hζ).surjective y
    rw [h, onFrame ζ hζ hu, onFrame ζ hζ hu, h, e]

theorem physical_all (T : FullMap) :
    T ∈ physicalPair ζ hζ ↔ ∀ u : F, u ≠ 0 → T ∈ endSpace (op ζ hζ u) := by
  constructor
  · intro h u hu
    have hi : decoded ζ hζ T ∈ innerPair ζ hζ :=
      ⟨(decoded_iff ζ hζ T (one_mul (1 : F))).mp h.1,
       (decoded_iff ζ hζ T (by decide : (2 : F)*3 = 1)).mp h.2⟩
    obtain ⟨v,hv⟩ := every_unit u hu
    have hn : v ≠ 0 := by
      intro e
      rw [e,mul_zero] at hv
      exact (by decide : (0 : F) ≠ 1) hv
    exact (decoded_iff ζ hζ T hv).mpr ((full_action ζ hζ _).mp hi v hn)
  · intro h
    exact ⟨h 1 (by decide),h 2 (by decide)⟩

end BHP3Rect.Full
