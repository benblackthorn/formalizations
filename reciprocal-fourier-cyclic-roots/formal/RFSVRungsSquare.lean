module

public import RFSVRungsLadder
public import RFSVRungsRadical

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

open Polynomial

variable {k ι : Type*} [Field k] [Fintype ι]

/-- The parameter acts regularly on the actual quotient stalk. The marked
point is over zero with coordinates p. We use only isolation in that fibre. -/
theorem square_parameter (G : ι → MvPolynomial ι k[X]) (J : Ideal (MvPolynomial ι k[X]))
    (hJ : J = Ideal.span (Set.range G)) (Q : Ideal (MvPolynomial ι k[X] ⧸ J))
    [Q.IsPrime] [Algebra.QuasiFiniteAt k[X] (S := MvPolynomial ι k[X] ⧸ J) Q] (p : ι → k)
    (hzero : ∀ f : k[X], algebraMap k[X] (MvPolynomial ι k[X] ⧸ J) f ∈ Q ↔ f.eval 0 = 0)
    (hpoint : ∀ i, Ideal.Quotient.mk J (translated (C ∘ p) i) ∈ Q) :
    ∀ y : Localization.AtPrime Q,
      algebraMap k[X] (Localization.AtPrime (R := MvPolynomial ι k[X] ⧸ J) Q) X * y = 0 →
      y = 0 := by
  let t : MvPolynomial ι k[X] := MvPolynomial.C X
  let φ := algebraMap (MvPolynomial ι k[X]) (ambient J Q)
  have he : Ideal.Quotient.mk J t = algebraMap k[X] (MvPolynomial ι k[X] ⧸ J) X := by
    rw [IsScalarTower.algebraMap_apply k[X] (MvPolynomial ι k[X]) (MvPolynomial ι k[X] ⧸ J),
      Ideal.Quotient.algebraMap_eq, MvPolynomial.algebraMap_eq]
  rw [IsScalarTower.algebraMap_apply k[X] (MvPolynomial ι k[X] ⧸ J)
    (Localization.AtPrime (R := MvPolynomial ι k[X] ⧸ J) Q) X, ← he]
  apply parameter_transfer J Q t
  have hrad (i : ι) : φ (translated (C ∘ p) i) ∈
      (localEquations J Q ⊔ Ideal.span {φ t}).radical :=
    marked_radical J Q hzero t he _ (hpoint i)
  have heq : localEquations J Q = Ideal.span (Set.range (φ ∘ G)) := by
    calc
      localEquations J Q = (Ideal.span (Set.range G)).map φ :=
        congrArg (fun I : Ideal (MvPolynomial ι k[X]) => I.map φ) hJ
      _ = Ideal.span (Set.range (φ ∘ G)) := by rw [Ideal.map_span, Set.range_comp]
  rw [heq] at hrad ⊢
  exact local_quotient_regular (prepoint J Q).primeCompl X X_ne_zero (C ∘ p) (φ ∘ G) hrad

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
