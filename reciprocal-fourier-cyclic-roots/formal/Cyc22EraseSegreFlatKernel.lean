module

public import Cyc22EraseSegreFlatSlice

public section

/- The same lifted basis in every fibre where Q(t) is nonzero.
   No regularity of s−t is assumed. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.FibreBasis
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {ι : Type} [Fintype ι]

variable {s : R} {B : ι → R} {Q : Param} {t : ℂ}

/-- Lift the *relation*, not a regularity assumption on the translated
    parameter. Clear the representative modulo s−t using the same Q. -/
theorem slice_kernel (cover : Cover s B Q)
    (free : ∀ f, blend s B f = 0 → ∀ i, f i = 0) (nz : ev t Q ≠ 0)
    (c : ι → ℂ) (h : combine (atSlot (translated s t) B) c = 0) : c = 0 := by
  have dead := blend_at (translated_read s t) B (con c)
  rw [constants,h] at dead
  obtain ⟨v,hv⟩ := multiple_of_zero _ _ dead
  obtain ⟨n,f,hf⟩ := cover v
  have relation :
      blend s B (fun i => Q^n * con c i - linearFactor t * f i) = 0 := by
    rw [blend_sub,blend_mul,blend_mul,map_pow,linearFactor_eval,hv,← hf,
      mul_left_comm,sub_self]
  funext i
  have eqn := congrArg (ev t) (free _ relation i)
  have read : ev t (con c i) = c i := congrFun (constants t c) i
  rw [map_sub,map_mul,map_mul,map_pow,read,linearFactor_zero,zero_mul,sub_zero,map_zero] at eqn
  exact (mul_eq_zero.mp eqn).resolve_left (pow_ne_zero n nz)

theorem slice_frame (cover : Cover s B Q)
    (free : ∀ f, blend s B f = 0 → ∀ i, f i = 0) (nz : ev t Q ≠ 0) :
    Frame (translated s t) B := by
  refine ⟨?_,slice_onto cover nz⟩
  intro c d same
  apply sub_eq_zero.mp
  apply slice_kernel cover free nz
  rw [map_sub,same,sub_self]

/-- Linear equivalence from coefficient functions to the special fibre using a frame. -/
@[expose] def coordinates (s : R) (B : ι → R) (basis : Frame s B) :
    (ι → ℂ) ≃ₗ[ℂ] Fibre s where
  toFun := combine (atSlot s B)
  invFun x := Classical.choose (basis.2 x)
  left_inv _ := basis.1 (Classical.choose_spec (basis.2 _))
  right_inv x := Classical.choose_spec (basis.2 x)
  map_add' x y := map_add (combine (atSlot s B)) x y
  map_smul' u x := map_smul (combine (atSlot s B)) u x

end Plane.Interior.Spread.FibreBasis
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
