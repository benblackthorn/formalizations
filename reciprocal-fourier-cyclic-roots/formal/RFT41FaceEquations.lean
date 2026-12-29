module

public import RFCompactPolynomial
public import RFT41FaceStatement
public import RFAffinePolynomial

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41

open Module

open Decone Compactness

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {L : I → Dual ℂ E} (P : Patch L) (w : I → ℂ)

omit [DecidableEq I] in
/-- The two presentations coincide row by row, including the inverse of L_j. -/
theorem equations_same : P.equations w = equations L w P.j P.o := by
  funext s
  rcases s with k | i
  · exact Decone.form_apply (L := L) w (P.invs (S := MvPolynomial P.J ℂ) MvPolynomial.X)
      (P.b k)
  · exact congrArg (fun z : MvPolynomial P.J ℂ => z * MvPolynomial.X (Sum.inr i) - 1)
      (P.at_apply (P.x (S := MvPolynomial P.J ℂ) MvPolynomial.X) (L i))

omit [DecidableEq I] in
theorem length_same (m : ℤ) :
    (Module.Finite ℂ (P.Scheme w) ∧ (finrank ℂ (P.Scheme w) : ℤ) = m) ↔
      lengthIs (equations L w P.j P.o) m := by
  exact iff_of_eq (congrArg (fun F : P.J → MvPolynomial P.J ℂ => lengthIs F m)
    (equations_same P w))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41
