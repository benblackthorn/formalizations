module

public import RFSVTubeValues
public import RFSVTubeMinimal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

variable (σ : Type*) {A : Type*} [CommRing A] [Algebra ℂ A]
  [Algebra (MvPolynomial σ ℂ) A] [IsScalarTower ℂ (MvPolynomial σ ℂ) A]

/-- Coordinate of a character read from the corresponding polynomial variable. -/
noncomputable abbrev project (χ : A →ₐ[ℂ] ℂ) (i : σ) : ℂ :=
  χ (algebraMap (MvPolynomial σ ℂ) A (MvPolynomial.X i))

theorem project_eval (χ : A →ₐ[ℂ] ℂ) :
    χ.toRingHom.comp (algebraMap (MvPolynomial σ ℂ) A) =
      MvPolynomial.eval (project σ χ) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change χ (algebraMap (MvPolynomial σ ℂ) A (MvPolynomial.C c)) = _
    rw [MvPolynomial.eval_C, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial σ ℂ) A,
      AlgHom.commutes, Algebra.algebraMap_self_apply]
  · intro i
    change project σ χ i = _
    rw [MvPolynomial.eval_X]

variable [IsDomain A] [Algebra.FiniteType ℂ A]
  [Algebra.IsIntegral (MvPolynomial σ ℂ) A] [Module.IsTorsionFree (MvPolynomial σ ℂ) A]

theorem project_realizes : Realizes (project σ (A := A)) := by
  constructor
  intro x
  have hx : IsIntegral (MvPolynomial σ ℂ) x := Algebra.IsIntegral.isIntegral x
  refine ⟨minpoly (MvPolynomial σ ℂ) x, minpoly.monic hx, ?_⟩
  intro z y
  constructor
  · intro hy
    have hc (c : ℂ) : MvPolynomial.eval z (algebraMap ℂ (MvPolynomial σ ℂ) c) = c := by
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
    obtain ⟨χ, hχ, he⟩ := lift_root x _ hc y hy
    refine ⟨χ, ?_, he⟩
    rw [project_eval σ χ] at hχ
    funext i
    simpa only [MvPolynomial.eval_X] using DFunLike.congr_fun hχ (MvPolynomial.X i)
  · rintro ⟨χ, rfl, rfl⟩
    rw [← project_eval σ χ]
    exact specialized_root x χ.toRingHom

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
