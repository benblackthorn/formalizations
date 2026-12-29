module

public import RFT21PencilMarks
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

/- The literal graph on the two original variable copies. The target
   is the anchored chart with an inverse for every labelled form. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Pencil
open BoundaryFibre
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Value of an ideal-profile equation on a pair of coordinate families. -/
@[expose] def raw (x z : G → R) (i : Option (Label G)) : R :=
  MvPolynomial.aeval (Sum.elim x z)
    (equations (forward G) (backward G) (idealPowers G) 0 i)

omit [DecidableEq G] in
theorem read_anchor (x z : G → R) : raw G x z none = 0 ↔ x 0 = 1 := by
  simp only [raw,equations,map_sub,MvPolynomial.aeval_X,map_one,sub_eq_zero]; rfl

omit [DecidableEq G] in
theorem read_mark (x z : G → R) (i : Label G) :
    raw G x z (some i) = 0 ↔ forms G x i * against G z i = stamp G i := by
  cases i with
  | inl g =>
    rw [central_time]
    simp only [raw,equations,map_sub,map_mul,MvPolynomial.aeval_X,map_one,sub_eq_zero]; rfl
  | inr χ =>
    simp only [raw,equations,map_sub,map_mul,map_sum,MvPolynomial.aeval_C,
      MvPolynomial.aeval_X,sub_eq_zero]; rfl

omit [DecidableEq G] in
theorem graph_iff (x z : G → R) :
    (∀ i, raw G x z i = 0) ↔ GraphRows G (stamp G) x z := by
  constructor
  · intro h
    exact ⟨(read_anchor G x z).mp (h none),fun i => (read_mark G x z i).mp (h (some i))⟩
  · intro h i
    cases i with
    | none => exact (read_anchor G x z).mpr h.1
    | some l => exact (read_mark G x z l).mpr (h.2 l)

/-- Evaluation of the ideal-profile quotient at a solution. -/
@[expose] def evaluate (x z : G → R) (h : ∀ i, raw G x z i = 0) : idealScheme G →ₐ[ℂ] R := by
  let J := Ideal.span (Set.range (equations (forward G) (backward G) (idealPowers G) 0))
  let f : MvPolynomial (G ⊕ G) ℂ →ₐ[ℂ] R := MvPolynomial.aeval (Sum.elim x z)
  have kill : J ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  exact Ideal.Quotient.liftₐ (R₁:=ℂ) J f (fun _ hu => kill hu)

end Pencil
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
