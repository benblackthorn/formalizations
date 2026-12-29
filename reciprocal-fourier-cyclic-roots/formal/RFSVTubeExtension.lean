module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A]
  [Algebra.FiniteType ℂ A]

theorem character_at_maximal (M : Ideal A) [M.IsMaximal] :
    ∃ χ : A →ₐ[ℂ] ℂ, ∀ a ∈ M, χ a = 0 := by
  let : Field (A ⧸ M) := Ideal.Quotient.field M
  let : Module.Finite ℂ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ M)
  let : Algebra.IsAlgebraic ℂ (A ⧸ M) := by
    rw [Algebra.isAlgebraic_iff_isIntegral]
    infer_instance
  let ψ : (A ⧸ M) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ ℂ M), ?_⟩
  intro a ha
  change ψ (Ideal.Quotient.mk M a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- Lying over for a possibly noninjective integral homomorphism. The chosen
constants ensure extension of values, not merely equality of zero sets. -/
theorem extend_values (f : B →+* A) (hf : f.IsIntegral) (g : B →+* ℂ)
    (hker : RingHom.ker f ≤ RingHom.ker g) (c : ℂ → B)
    (hfC : ∀ z, f (c z) = algebraMap ℂ A z) (hgC : ∀ z, g (c z) = z) :
    ∃ χ : A →ₐ[ℂ] ℂ, ∀ b, χ (f b) = g b := by
  let : Algebra B A := f.toAlgebra
  let : Algebra.IsIntegral B A := ⟨hf⟩
  let : (RingHom.ker g).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective g (fun z => ⟨c z, hgC z⟩)
  obtain ⟨M, hm, he⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := A) (RingHom.ker g) hker
  let : M.IsMaximal := hm
  obtain ⟨χ, hχ⟩ := character_at_maximal M
  refine ⟨χ, fun b => ?_⟩
  have hmem : b - c (g b) ∈ M.under B := by
    rw [he, RingHom.mem_ker, map_sub, hgC, sub_self]
  have h := hχ (f (b - c (g b))) hmem
  rw [map_sub, hfC, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply] at h
  exact sub_eq_zero.mp h

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
