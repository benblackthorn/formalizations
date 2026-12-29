module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

/- The exact ambient quotient generators, over any ideal. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Readback
open scoped BigOperators Classical

variable {σ : Type} (J : Ideal (MvPolynomial σ ℂ))

/-- Class of an individual variable modulo a polynomial ideal. -/
@[expose] def slot (i : σ) : MvPolynomial σ ℂ ⧸ J :=
  Ideal.Quotient.mkₐ ℂ J (MvPolynomial.X i)

theorem slot_eval (p : MvPolynomial σ ℂ) :
    MvPolynomial.aeval (slot J) p = Ideal.Quotient.mkₐ ℂ J p := by
  induction p using MvPolynomial.induction_on with
  | C b =>
    rw [MvPolynomial.aeval_C]
    exact ((Ideal.Quotient.mkₐ ℂ J).commutes b).symm
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,hp,MvPolynomial.aeval_X]; rfl

theorem slot_ext {R : Type*} [CommRing R] [Algebra ℂ R]
    (f g : (MvPolynomial σ ℂ ⧸ J) →ₐ[ℂ] R)
    (h : ∀ i, f (slot J i) = g (slot J i)) : f = g := by
  apply AlgHom.ext
  intro u
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) J u
  induction p using MvPolynomial.induction_on with
  | C b =>
    have hc : Ideal.Quotient.mkₐ ℂ J (MvPolynomial.C b) =
        algebraMap ℂ (MvPolynomial σ ℂ ⧸ J) b := (Ideal.Quotient.mkₐ ℂ J).commutes b
    rw [hc,f.commutes,g.commutes]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    have hi : f (Ideal.Quotient.mkₐ ℂ J (MvPolynomial.X i)) =
        g (Ideal.Quotient.mkₐ ℂ J (MvPolynomial.X i)) := h i
    simp only [map_mul,hp,hi]

end Readback
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
