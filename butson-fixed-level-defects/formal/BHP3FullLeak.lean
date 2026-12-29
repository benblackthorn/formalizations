module

public import BHP3FullPrimary

import Mathlib.Data.Matrix.Mul

public section

/- A nonzero centered fixed vector would give a mixed block from
the gauge, by evaluating just one gauge coordinate. -/
namespace BHP3Rect.Full
open Gauss Spectrum.Listed Paired

/-- Map one gauge coordinate to the chosen vector in the centered summand. -/
noncomputable def leak (y : Vec) : Screen →ₗ[ℂ] Screen where
  toFun x := splitAt 0 (high x (.inl anchor) • y)
  map_add' x z := by
    apply equal_parts
    · exact (add_zero (0 : Gauge)).symm
    · exact add_smul (high x (.inl anchor)) (high z (.inl anchor)) y
  map_smul' c x := by
    apply equal_parts
    · exact (smul_zero c : c • (0 : Gauge) = 0).symm
    · exact (smul_smul c (high x (.inl anchor)) y).symm

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

theorem low_no_fixed {y : Vec} (hy : letter (phase ζ hζ) (10 : ℂ)⁻¹ 1 y = y) :
    y = 0 := by
  let A := letter (phase ζ hζ) (10 : ℂ)⁻¹ 1
  have he : leak y ∈ endSpace (chart ζ hζ 1) := by
    rw [end_iff]
    intro x
    apply equal_parts
    · change (1 : Panel).mulVec 0 = 0
      rw [Matrix.one_mulVec]
    · change A (high x (.inl anchor) • y) =
        (1 : Panel).mulVec (high x) (.inl anchor) • y
      have hs : A y = y := hy
      rw [map_smul,hs,Matrix.one_mulVec]
  obtain ⟨D,T,_,ht⟩ := (no_mixing ζ hζ _).mp he
  have h := congrArg (fun M : Screen →ₗ[ℂ] Screen => low (M (splitAt 1 0))) ht
  change (1 : ℂ) • y = T 0 at h
  rw [one_smul,map_zero] at h
  exact h

theorem fixed_original (x : Tape ℂ) :
    op ζ hζ 1 x = x ↔ ∃ g : Gauge, x = veil g := by
  constructor
  · intro h
    obtain ⟨f,rfl⟩ := (fullFrame ζ hζ).surjective x
    rw [onFrame ζ hζ (one_mul (1 : F))] at h
    have e := low_no_fixed ζ hζ (y := low f)
      (congrArg low ((fullFrame ζ hζ).injective h))
    refine ⟨high f,?_⟩
    rw [fullFrame_apply,e,map_zero]
    exact add_zero _
  · rintro ⟨g,rfl⟩
    exact fixed_first ζ hζ (fun i => g (.inl i)) (tail g)

end BHP3Rect.Full
