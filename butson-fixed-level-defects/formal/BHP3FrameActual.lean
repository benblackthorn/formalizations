module

public import BHP3FrameLetters
public import Mathlib.LinearAlgebra.Dimension.Constructions

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

/- A single basis and its inverse at a physical fifth root. The
same two maps serve all unit exponents, including 1 and 2. -/
namespace BHP3Rect.Paired
open Gauss Spectrum Spectrum.Listed

variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

/-- Turn a bijective linear map into a coordinate equivalence. -/
@[expose] noncomputable def reciprocal (f : V →ₗ[ℂ] U)
    (hi : Function.Injective f) (hs : Function.Surjective f) : V ≃ₗ[ℂ] U where
  toFun := f
  invFun y := Classical.choose (hs y)
  left_inv x := hi (Classical.choose_spec (hs (f x)))
  right_inv y := Classical.choose_spec (hs y)
  map_add' x y := map_add f x y
  map_smul' c x := map_smul f c x

/-- Character on the five residues determined by the primitive fifth root. -/
@[expose] noncomputable def phase (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) : Phase ℂ :=
  Integral.powers ζ hζ.pow_eq_one

/-- Common coordinates for the zero-margin space across the Galois operators. -/
noncomputable def aligned (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) : Vec ≃ₗ[ℂ] centered := by
  have hn : (phase ζ hζ).val 1 ≠ 1 := (guards hζ).1
  have hi := intoW_injective hn (guards hζ).2.1
  have hdim : Module.finrank ℂ Vec = Module.finrank ℂ centered := by
    rw [Module.finrank_fintype_fun_eq_card, key_card, (literal_centered_dimension ζ hζ).1]
  exact reciprocal (intoW hn) hi
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi)

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

theorem aligned_action {u v : F} (hu : u*v = 1) (x : Vec) :
    (literal (phase ζ hζ) (10 : ℂ)⁻¹ u).mulVec (aligned ζ hζ x).val =
      (aligned ζ hζ (letter (phase ζ hζ) (10 : ℂ)⁻¹ v x)).val :=
  combine_action (guards hζ).1 (guards hζ).2.1 hu x

theorem unit_stays {u v : F} (hu : u*v = 1) (y : centered) :
    (literal (phase ζ hζ) (10 : ℂ)⁻¹ u).mulVec y.val ∈ centered := by
  obtain ⟨x,rfl⟩ := (aligned ζ hζ).surjective y
  rw [aligned_action ζ hζ hu]
  exact (aligned ζ hζ _).property

/-- Restriction of the rectangle operator to arrays with zero row and column sums. -/
noncomputable def physical (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)
    (u v : F) (hu : u*v = 1) : centered →ₗ[ℂ] centered where
  toFun y := ⟨(literal (phase ζ hζ) (10 : ℂ)⁻¹ u).mulVec y.val,unit_stays ζ hζ hu y⟩
  map_add' y z := Subtype.ext (Matrix.mulVec_add (literal (phase ζ hζ) (10 : ℂ)⁻¹ u) y.val z.val)
  map_smul' c y := Subtype.ext (Matrix.mulVec_smul (literal (phase ζ hζ) (10 : ℂ)⁻¹ u) c y.val)

theorem aligned_physical {u v : F} (hu : u*v = 1) (x : Vec) :
    physical ζ hζ u v hu (aligned ζ hζ x) =
      aligned ζ hζ (letter (phase ζ hζ) (10 : ℂ)⁻¹ v x) :=
  Subtype.ext (aligned_action ζ hζ hu x)

theorem primary_dimension :
    Module.finrank ℂ (endSpace (letter (phase ζ hζ) (10 : ℂ)⁻¹ 1)) = 257 := by
  have e := carryEnd (aligned ζ hζ) (aligned_physical ζ hζ (one_mul (1 : F)))
  have he : physical ζ hζ 1 1 (one_mul (1 : F)) =
      restrictW (literal (phase ζ hζ) (10 : ℂ)⁻¹ 1) (literal_margins ζ hζ) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    rfl
  rw [e.finrank_eq, he]
  exact (literal_centered_dimension ζ hζ).2

end BHP3Rect.Paired
