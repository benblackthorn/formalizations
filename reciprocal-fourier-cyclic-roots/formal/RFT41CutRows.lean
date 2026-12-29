module

public import RFT41LogTrim
public import RFT41ProductEquivalence
import Mathlib.Algebra.MvPolynomial.Eval

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Set of labels other than the one to be removed. -/
abbrev Old := @CyclicLocalizationFragment.LogChart.Rest

/-- Restriction of the labelled forms to the retained indices. -/
noncomputable abbrev old (L : I → Dual ℂ E) (d : I) (i : Old d) := L i.val

/-- Original patch viewed on the deleted arrangement. -/
noncomputable abbrev lower (hj : P.j ≠ d) : Patch (old L d) :=
  ⟨⟨P.j, hj⟩, P.o, P.unit⟩

/-- Direction weights based at the retained normalization label. -/
noncomputable abbrev oldW (hj : P.j ≠ d) : Old d → ℂ := direction (lower P d hj).j

/-- Replace the equation at the distinguished inverse slot by a chosen polynomial. -/
noncomputable abbrev replaceRow (f : MvPolynomial P.J ℂ) (q : P.J) :=
  if q = Sum.inr d then f else P.equations (direction P.j) q

/-- Omitted form evaluated at the polynomial patch point. -/
noncomputable abbrev pole := P.atCoords (P.x (S := MvPolynomial P.J ℂ) MvPolynomial.X) (L d)

/-- System with the distinguished inverse variable set to zero. -/
noncomputable abbrev eraseRows := replaceRow P d (MvPolynomial.X (.inr d))
/-- System with the form at the distinguished label set to zero. -/
noncomputable abbrev sliceRows := replaceRow P d (pole P d)

omit [Fintype I] [DecidableEq I] in
theorem read_pole (x : P.J → A) :
    MvPolynomial.aeval x (pole P d) = P.atCoords (P.x x) (L d) := by
  rw [pole, P.at_map]
  have h : (MvPolynomial.aeval (R := ℂ) x) ∘
      P.x (S := MvPolynomial P.J ℂ) MvPolynomial.X = P.x x :=
    funext fun k => MvPolynomial.aeval_X x (.inl k)
  rw [h]

theorem centre_eq : ProductPencil.centre P d =
    replaceRow P d (MvPolynomial.X (.inr d) * pole P d) := by
  funext q
  by_cases h : q = .inr d
  · rw [ProductPencil.centre, replaceRow, ite_eq_left h, ite_eq_left h, h]
    change pole P d * MvPolynomial.X (.inr d) - 1 + 1 =
      MvPolynomial.X (.inr d) * pole P d
    rw [sub_add_cancel, mul_comm]
  · simp only [ProductPencil.centre, replaceRow, ite_eq_right h, add_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
