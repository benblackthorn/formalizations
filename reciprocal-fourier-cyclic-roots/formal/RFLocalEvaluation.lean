module

public import RFSVBasisLengths
public import Mathlib.RingTheory.Localization.Basic
import Mathlib.LinearAlgebra.Dimension.Finite

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart

open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {J : Type*} (G : J → MvPolynomial J ℂ) (p : J → ℂ)

attribute [local instance] prime_at_char

/-- Kernel of polynomial evaluation at the marked point. -/
noncomputable abbrev markIdeal :=
  (charPoint (MvPolynomial.aeval (R := ℂ) p)).asIdeal

theorem point_units (d : (markIdeal p).primeCompl) :
    IsUnit ((MvPolynomial.aeval (R := ℂ) p) d.val) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact d.property (RingHom.mem_ker.mpr h)

/-- Evaluation extended to the localization at the marked point. -/
noncomputable abbrev evaluateLoc : PointLoc p →ₐ[ℂ] ℂ :=
  IsLocalization.liftAlgHom (M := (markIdeal p).primeCompl)
    (f := MvPolynomial.aeval (R := ℂ) p) (point_units p)

theorem evaluateLoc_apply (f : MvPolynomial J ℂ) :
    evaluateLoc p (algebraMap (MvPolynomial J ℂ) (PointLoc p) f) =
      MvPolynomial.eval p f := by
  exact IsLocalization.lift_eq (S := PointLoc p) (M := (markIdeal p).primeCompl)
    (g := MvPolynomial.eval p) (point_units p) f

variable (hp : ∀ j, MvPolynomial.eval p (G j) = 0)

include hp in
theorem point_ideal_le :
    rowsIn (PointLoc p) G ≤ RingHom.ker (evaluateLoc p).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact RingHom.mem_ker.mpr ((evaluateLoc_apply p _).trans (hp j))

/-- Evaluation on the local quotient by the point equations. -/
noncomputable def pointEval : PointFactor G p →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (evaluateLoc p) fun _ h =>
    RingHom.mem_ker.mp (point_ideal_le G p hp h)

include hp in
theorem point_nontrivial : Nontrivial (PointFactor G p) := by
  refine ⟨0, 1, ?_⟩
  intro h
  have he := congrArg (pointEval G p hp) h
  rw [map_zero, map_one] at he
  exact zero_ne_one he

include hp in
theorem point_pos (hf : Module.Finite ℂ (PointFactor G p)) :
    0 < FreeBasis.pointLength G p := by
  let : Module.Finite ℂ (PointFactor G p) := hf
  let : Nontrivial (PointFactor G p) := point_nontrivial G p hp
  exact Module.finrank_pos_iff.mpr inferInstance

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.LocalChart
