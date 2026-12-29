module

public import RFT31EdgeRows
public import RFT21NegativeFinite
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

/- Points of the actual fibre evaluate the full scheme. The evaluation
   need not detect nilpotents; finiteness of the scheme came first. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open BoundaryFibre
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {r : ℝ} {x : G → ℂ}

open Legendre.Kary.Signed.Laurent.FourierNewton.BoundaryFibre renaming paired → pointSlots

omit [DecidableEq G] in
theorem point_equations
    (hx : x ∈ fibre (forward G) (backward G) (negativePowers G r) 0)
    (i : Option (Label G)) :
    MvPolynomial.aeval (pointSlots x)
      (equations (forward G) (backward G) (negativePowers G r) 0 i) = 0 := by
  rcases hx with ⟨ha,hn,hp⟩
  rcases i with _ | (g | χ)
  · simp only [equations,map_sub,MvPolynomial.aeval_X,map_one]
    exact sub_eq_zero.mpr ha
  · simp only [equations,map_sub,map_mul,MvPolynomial.aeval_X,map_one]
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (hn g))
  · simp only [equations,map_sub,map_mul,map_sum,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
    exact sub_eq_zero.mpr (hp χ)

/-- Evaluation of the graph algebra at a normalized solution. -/
def pointEval (hx : x ∈ fibre (forward G) (backward G) (negativePowers G r) 0) :
    Graph G r →ₐ[ℂ] ℂ := by
  let f : MvPolynomial (G ⊕ G) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval (pointSlots x)
  have killed_all : graphIdeal G r ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact point_equations G hx i
  exact Ideal.Quotient.liftₐ (R₁ := ℂ) (graphIdeal G r) f (fun _ ha => killed_all ha)

omit [DecidableEq G] in
theorem point_source
    (hx : x ∈ fibre (forward G) (backward G) (negativePowers G r) 0) (g : G) :
    pointEval G hx (source G r g) = x g := by
  change MvPolynomial.aeval (pointSlots x)
    (MvPolynomial.X (.inl g) : MvPolynomial (G ⊕ G) ℂ) = x g
  rw [MvPolynomial.aeval_X]; rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
