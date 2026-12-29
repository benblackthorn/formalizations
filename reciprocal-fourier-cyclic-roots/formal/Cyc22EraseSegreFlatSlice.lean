module

public import RFT21ModuleFrameInterface
public import Cyc22EraseSegreFlatBasis

public section

/- The same lifted basis in every fibre where Q(t) is nonzero.
   No regularity of s−t is assumed. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.FibreBasis
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {ι : Type} [Fintype ι]

open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint

/-- Parameter minus the image of the selected complex scalar. -/
@[expose] def translated := @Comparison.gap
/-- Monic linear polynomial vanishing at the chosen parameter. -/
@[expose] def linearFactor (t : ℂ) : Param := Polynomial.X - algebraMap ℂ Param t

theorem linearFactor_eval (s : R) (t : ℂ) : ev s (linearFactor t) = translated s t := by
  rw [linearFactor,map_sub,ev_X,(ev s).commutes,translated]

theorem linearFactor_zero (t : ℂ) : ev t (linearFactor t) = 0 := by
  rw [linearFactor_eval,translated]
  exact sub_self t

theorem translated_read (s : R) (t : ℂ) :
    specialize (translated s t) s = algebraMap ℂ (Fibre (translated s t)) t := by
  let z := translated s t
  have h := parameter_zero z
  change specialize z (s - algebraMap ℂ R t) = 0 at h
  rw [map_sub,(specialize z).commutes,sub_eq_zero] at h
  exact h

omit [Fintype ι] in
theorem constants (t : ℂ) (c : ι → ℂ) : (fun i => ev t (con c i)) = c := by
  funext i
  exact (ev t).commutes _

variable {s : R} {B : ι → R} {Q : Param} {t : ℂ}

theorem slice_onto (cover : Cover s B Q) (nz : ev t Q ≠ 0) :
    Function.Surjective (combine (atSlot (translated s t) B)) := by
  let z := translated s t
  have hs := translated_read s t
  intro x
  obtain ⟨n,f,hf⟩ := cover (repSpecial z x)
  have pushed := congrArg (specialize z) hf
  rw [map_mul,map_pow,move_eval hs,repSpecial_eq,blend_at hs] at pushed
  have scalar : algebraMap ℂ (Fibre z) (ev t Q ^ n) * x =
      combine (atSlot z B) (fun i => ev t (f i)) := by
    rw [map_pow]
    exact pushed
  have live : ev t Q ^ n ≠ 0 := pow_ne_zero _ nz
  refine ⟨(ev t Q ^ n)⁻¹ • (fun i => ev t (f i)),?_⟩
  rw [map_smul,← scalar,Algebra.smul_def,← mul_assoc,← map_mul,
    inv_mul_cancel₀ live,map_one,one_mul]

end Plane.Interior.Spread.FibreBasis
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
