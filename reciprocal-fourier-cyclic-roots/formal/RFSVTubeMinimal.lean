module

public import RFSVTubeExtension
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

open Polynomial

variable {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
  [Algebra.IsIntegral B A]

theorem integral_aeval (x : A) :
    (Polynomial.aeval x : B[X] →ₐ[B] A).toRingHom.IsIntegral := by
  let f := (Polynomial.aeval x : B[X] →ₐ[B] A).toRingHom
  have e : f.comp C = algebraMap B A := RingHom.ext (fun b => Polynomial.aeval_C x b)
  intro a
  apply RingHom.IsIntegralElem.of_comp (f := (C : B →+* B[X]))
  change (f.comp C).IsIntegralElem a
  rw [e]
  exact (Algebra.isIntegral_def.mp (inferInstance : Algebra.IsIntegral B A)) a

omit [Algebra.IsIntegral B A] in
theorem specialized_root (x : A) (χ : A →+* ℂ) :
    (minpoly B x).eval₂ (χ.comp (algebraMap B A)) (χ x) = 0 := by
  rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]

variable [IsDomain B] [IsIntegrallyClosed B] [IsDomain A] [Module.IsTorsionFree B A]
  [Algebra ℂ B] [Algebra ℂ A] [IsScalarTower ℂ B A] [Algebra.FiniteType ℂ A]

/-- Each specialized root is attained by an honest character on A. Separability
is irrelevant: this lemma describes support, not algebraic multiplicity. -/
theorem lift_root (x : A) (e : B →+* ℂ) (he : ∀ c, e (algebraMap ℂ B c) = c)
    (y : ℂ) (hy : (minpoly B x).eval₂ e y = 0) :
    ∃ χ : A →ₐ[ℂ] ℂ, χ.toRingHom.comp (algebraMap B A) = e ∧ χ x = y := by
  let f := (Polynomial.aeval x : B[X] →ₐ[B] A).toRingHom
  let g := Polynomial.eval₂RingHom e y
  have hx : IsIntegral B x := Algebra.IsIntegral.isIntegral x
  have hker : RingHom.ker f ≤ RingHom.ker g := by
    rw [show RingHom.ker f = Ideal.span {minpoly B x} from minpoly.ker_eval hx,
      Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hy
  have hfC (z : ℂ) : f (C (algebraMap ℂ B z)) = algebraMap ℂ A z := by
    change Polynomial.aeval x (C (algebraMap ℂ B z)) = _
    rw [Polynomial.aeval_C, ← IsScalarTower.algebraMap_apply ℂ B A]
  have hgC (z : ℂ) : g (C (algebraMap ℂ B z)) = z := by
    change Polynomial.eval₂ e y (C (algebraMap ℂ B z)) = z
    rw [Polynomial.eval₂_C, he]
  obtain ⟨χ, hχ⟩ := extend_values f (integral_aeval x) g hker
    (fun z => C (algebraMap ℂ B z)) hfC hgC
  refine ⟨χ, ?_, ?_⟩
  · apply RingHom.ext
    intro b
    have h := hχ (C b)
    change χ (Polynomial.aeval x (C b)) = Polynomial.eval₂ e y (C b) at h
    rw [Polynomial.aeval_C, Polynomial.eval₂_C] at h
    exact h
  · have h := hχ X
    change χ (Polynomial.aeval x (X : B[X])) = Polynomial.eval₂ e y X at h
    rw [Polynomial.aeval_X, Polynomial.eval₂_X] at h
    exact h

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
