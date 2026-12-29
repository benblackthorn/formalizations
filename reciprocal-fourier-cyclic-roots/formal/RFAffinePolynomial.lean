module

public import RFCompactPolynomial
public import RFAffineBaseChange

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart Compactness Escape

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L)
  {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Patch equations evaluated at the polynomial variables. -/
noncomputable abbrev equations (η : I → ℂ) : P.J → MvPolynomial P.J ℂ :=
  P.system η MvPolynomial.X

/-- Coordinate algebra of the patch equations. -/
abbrev Scheme (η : I → ℂ) := CoordRing (P.equations η)

/-- Complex zero set of the patch equations. -/
noncomputable abbrev Zeros (η : I → ℂ) := solutions (P.equations η)

omit [DecidableEq I] in
theorem polynomial_eval (η : I → ℂ) (v : P.J → S) (j : P.J) :
    MvPolynomial.aeval v (P.equations η j) = P.system η v j := by
  have h := P.system_map (MvPolynomial.aeval (R := ℂ) v) η MvPolynomial.X j
  have he : MvPolynomial.aeval (R := ℂ) v ∘ MvPolynomial.X = v :=
    funext (MvPolynomial.aeval_X v)
  rw [he] at h
  exact h

omit [DecidableEq I] in
theorem zeros_iff (η : I → ℂ) (v : P.J → ℂ) :
    v ∈ P.Zeros η ↔ ∀ i, P.system η v i = 0 := by
  change (∀ i, MvPolynomial.aeval (R := ℂ) v (P.equations η i) = 0) ↔ _
  simp only [polynomial_eval]

omit [DecidableEq I] in
theorem zero_iff (η : I → ℂ) (ht : ∑ i, η i = 0) (v : P.J → ℂ) :
    v ∈ P.Zeros η ↔
      (∀ i, P.atCoords (P.x v) (L i) * P.invs v i = 1) ∧ form L η (P.invs v) = 0 :=
  (P.zeros_iff η v).trans (P.system_iff η ht v)

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
