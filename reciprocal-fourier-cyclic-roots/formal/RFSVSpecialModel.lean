module

public import RFSVSpecialOriginal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial Koszul

/-- The ambient ring is literally the polynomial localization at q; the
ideal has exactly the specified rows as generators. -/
abbrev PointLoc {ι k : Type*} [Field k] (q : ι → k) :=
  AtCharacter (MvPolynomial.aeval (R := k) q)

/-- Local polynomial ring at the point modulo the localized equations. -/
abbrev PointFactor {ι k : Type*} [Field k] (G : ι → MvPolynomial ι k) (q : ι → k) :=
  PointLoc q ⧸ rowsIn (PointLoc q) G

/-- Class of a polynomial in the local quotient at the point. -/
noncomputable abbrev localClass {ι k : Type*} [Field k] (G : ι → MvPolynomial ι k)
    (q : ι → k) (g : MvPolynomial ι k) : PointFactor G q :=
  Ideal.Quotient.mk _ (algebraMap (MvPolynomial ι k) (PointLoc q) g)

variable {k ι : Type*} [Field k] (F H : ι → MvPolynomial ι k)
  (p : ι → k) (hp : ∀ i, MvPolynomial.eval p (F i) = 0)
  (M : PrincipalChart k[X] (Total F H)
    (specialPoint F H p hp).asIdeal)

theorem matched_factor (ε : k) (β : AtLevel ε M.B →ₐ[k] k) (q : ι → k)
    (hq : ∀ i, MvPolynomial.eval q (fixedRows F H ε i) = 0)
    (h : Paired ε M.e (levelEval F H ε q hq) β) :
    Nonempty (PointFactor (fixedRows F H ε) q ≃ₐ[k] AtCharacter β) := by
  obtain ⟨_, E, _⟩ := factor_readback F H ε M.e M.same
    β q hq h (PointLoc q)
  exact ⟨E⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
