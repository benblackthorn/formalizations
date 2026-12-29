module

public import RFSVRungsPerturbation
public import Mathlib.Analysis.Complex.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

open Polynomial Koszul

variable {ι : Type*}

/-- Class of the base parameter in the quotient by the family ideal. -/
noncomputable abbrev param (J : Ideal (MvPolynomial ι ℂ[X])) : MvPolynomial ι ℂ[X] ⧸ J :=
  Ideal.Quotient.mk J (MvPolynomial.C X)

/-- Class of one coordinate variable in the family quotient. -/
noncomputable abbrev coord (J : Ideal (MvPolynomial ι ℂ[X])) (i : ι) :
    MvPolynomial ι ℂ[X] ⧸ J :=
  Ideal.Quotient.mk J (MvPolynomial.X i)

/-- A character of the total space is evaluation at its parameter and its
labelled coordinates. This includes all nonzero parameters. -/
theorem read_coordinates (J : Ideal (MvPolynomial ι ℂ[X]))
    (χ : (MvPolynomial ι ℂ[X] ⧸ J) →ₐ[ℂ] ℂ) (r : MvPolynomial ι ℂ[X]) :
    χ (Ideal.Quotient.mk J r) = atParameter (fun i => χ (coord J i)) (χ (param J)) r := by
  let π := χ.toRingHom.comp (Ideal.Quotient.mk J)
  have hc : π.comp MvPolynomial.C = evalRingHom (χ (param J)) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      change χ (algebraMap ℂ (MvPolynomial ι ℂ[X] ⧸ J) c) = (C c).eval (χ (param J))
      rw [AlgHom.commutes, Algebra.algebraMap_self_apply, eval_C]
    · change χ (param J) = X.eval (χ (param J))
      rw [eval_X]
  have hπ : π = atParameter (fun i => χ (coord J i)) (χ (param J)) := by
    apply MvPolynomial.ringHom_ext
    · intro f
      exact (DFunLike.congr_fun hc f).trans
        (MvPolynomial.eval₂Hom_C (evalRingHom (χ (param J))) (fun j => χ (coord J j)) f).symm
    · intro i
      exact (MvPolynomial.eval₂Hom_X' (evalRingHom (χ (param J)))
        (fun j => χ (coord J j)) i).symm
  exact DFunLike.congr_fun hπ r

theorem read_equations (F H : ι → MvPolynomial ι ℂ)
    (χ : (MvPolynomial ι ℂ[X] ⧸ equations F H) →ₐ[ℂ] ℂ) (i : ι) :
    MvPolynomial.eval (fun j => χ (coord (equations F H) j))
      (F i + MvPolynomial.C (χ (param (equations F H))) * H i) = 0 := by
  rw [← family_at, ← read_coordinates]
  have h : family F H i ∈ equations F H := Ideal.subset_span (Set.mem_range_self i)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, map_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
