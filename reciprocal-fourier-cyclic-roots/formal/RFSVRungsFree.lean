module

public import RFSVRungsSquare
public import RFSVZmtPolynomial
import Mathlib.RingTheory.ZariskisMainTheorem

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

open Polynomial

variable {k ι : Type*} [Field k] [Fintype ι]

/-- The given prime is an open singleton in its parameter fibre. -/
abbrev isolatedFibre {B : Type*} [CommRing B] [Algebra k[X] B] (q : PrimeSpectrum B) :=
  IsOpen (X := PrimeSpectrum.comap (algebraMap k[X] B) ⁻¹'
    {q.comap (algebraMap k[X] B)}) {⟨q, rfl⟩}

/-- A finite free principal model of any marked square polynomial family over
the affine line. No prior flatness, regular sequence or model is supplied. -/
theorem square_free_principal_model (G : ι → MvPolynomial ι k[X])
    (J : Ideal (MvPolynomial ι k[X])) (hJ : J = Ideal.span (Set.range G))
    (q : PrimeSpectrum (MvPolynomial ι k[X] ⧸ J)) (p : ι → k)
    (hzero : ∀ f : k[X],
      algebraMap k[X] (MvPolynomial ι k[X] ⧸ J) f ∈ q.asIdeal ↔ f.eval 0 = 0)
    (hpoint : ∀ i, Ideal.Quotient.mk J (translated (C ∘ p) i) ∈ q.asIdeal)
    (hiso : isolatedFibre (k := k) (B := MvPolynomial ι k[X] ⧸ J) q) :
    Nonempty (FreePrincipalModel k[X] (A := MvPolynomial ι k[X] ⧸ J) q.asIdeal) := by
  let : Algebra.QuasiFiniteAt k[X] (S := MvPolynomial ι k[X] ⧸ J) q.asIdeal :=
    Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber
      (R := k[X]) (S := MvPolynomial ι k[X] ⧸ J) q hiso
  exact polynomial_free_principal_model (A := MvPolynomial ι k[X] ⧸ J) q hzero hiso
    (square_parameter G J hJ q.asIdeal p hzero hpoint)

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
