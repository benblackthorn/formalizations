module

public import RFFibreLabels
public import RFFibreProduct

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w : I → ℂ} {R : Finset I} (A : Entry L w R)
  (P : Patch L) (η : I → ℂ) (ht : ∑ i, η i = 0) (hr : ∑ i ∈ R, η i ≠ 0)
  {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Polynomial system in the moving boundary coordinates. -/
noncomputable abbrev chartSystem := movingPoly A.P (basisAt A) η

/-- Identification of ordinary solutions with zeros of the patch polynomials. -/
noncomputable abbrev ordinaryPoint (B : Type*) [CommRing B] [Algebra ℂ B] :
    Point (P.equations η) B ≃ P.Roots η B where
  toFun p := ⟨p.val, fun i => (P.polynomial_eval η p.val i).symm.trans (p.property i)⟩
  invFun p := ⟨p.val, fun i => (P.polynomial_eval η p.val i).trans (p.property i)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem moving_eval (v : Idx A → S) (i : Idx A) :
    MvPolynomial.aeval v (chartSystem A η i) =
      movingRows A.P (basisAt A) η v i := by
  have h := map_moving A.P (basisAt A) (MvPolynomial.aeval (R := ℂ) v)
    η MvPolynomial.X i
  have he : MvPolynomial.aeval (R := ℂ) v ∘ MvPolynomial.X = v :=
    funext (MvPolynomial.aeval_X v)
  rw [he] at h
  exact h

/-- Identification of moving solutions with zeros of the chart polynomials. -/
noncomputable abbrev movingPoint (B : Type*) [CommRing B] [Algebra ℂ B] :
    Point (chartSystem A η) B ≃ Moving A.P (basisAt A) η B where
  toFun p := ⟨p.val, fun i => (moving_eval A η p.val i).symm.trans (p.property i)⟩
  invFun p := ⟨p.val, fun i => (moving_eval A η p.val i).trans (p.property i)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem support (h : ∑ i ∈ R, η i ≠ 0) : ∑ i ∈ A.D.R, η i ≠ 0 := by
  rw [A.support]
  exact h

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
