module

public import RFT41CutEuler

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

variable (hj : P.j ≠ d) {f : MvPolynomial P.J ℂ}

theorem mark_value (p : Point (replaceRow P d f) A) : MvPolynomial.aeval p.val f = 0 := by
  simpa only [replaceRow, ite_true] using p.property (Sum.inr d)

theorem mark_old (p : Point (replaceRow P d f) A) (i : Old d) :
    location P p.val (old L d i) * oldInv P d p.val i = 1 := by
  have h := p.property (Sum.inr i.val)
  have hn : (Sum.inr i.val : P.J) ≠ .inr d := fun e => i.property (Sum.inr.inj e)
  rw [replaceRow, ite_eq_right hn, P.polynomial_eval] at h
  exact sub_eq_zero.mp h

theorem mark_zero (p : Point (replaceRow P d f) A)
    (hp : location P p.val (L d) * P.invs p.val d = 0) :
    adjusted P d hj (oldInv P d p.val) (P.invs p.val d) = 0 := by
  apply full_zero P d hj p.val (mark_old P d p) hp
  intro k
  have h := p.property (Sum.inl k)
  have hn : (Sum.inl k : P.J) ≠ .inr d := by simp
  rw [replaceRow, ite_eq_right hn, P.polynomial_eval] at h
  exact h

theorem on_erasure (p : Point (eraseRows P d) A) : P.invs p.val d = 0 := by
  have h := mark_value P d (f := MvPolynomial.X (.inr d)) p
  rw [MvPolynomial.aeval_X] at h
  exact h

theorem on_slice (p : Point (sliceRows P d) A) : location P p.val (L d) = 0 := by
  have h := mark_value P d (f := pole P d) p
  rw [read_pole] at h
  exact h

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
