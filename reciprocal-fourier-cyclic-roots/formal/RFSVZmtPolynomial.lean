module

public import RFSVZmtFreePrincipal
public import RFSVZmtParameter
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.ZariskisMainTheorem

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel

open Polynomial

variable {k A : Type*} [Field k] [CommRing A] [Algebra k[X] A] [Algebra.FiniteType k[X] A]

/-- One parameter, any isolated special point. Inputs concern the given ring
and its actual local ring, not a separate finite-flat algebra. -/
theorem polynomial_free_principal_model (q : PrimeSpectrum A)
    (hzero : ∀ f : k[X], algebraMap k[X] A f ∈ q.asIdeal ↔ f.eval 0 = 0)
    (hiso : IsOpen (X := PrimeSpectrum.comap (algebraMap k[X] A) ⁻¹'
      {q.comap (algebraMap k[X] A)}) {⟨q, rfl⟩})
    (hreg : ∀ y : Localization.AtPrime q.asIdeal,
      algebraMap k[X] (Localization.AtPrime q.asIdeal) X * y = 0 → y = 0) :
    Nonempty (FreePrincipalModel k[X] q.asIdeal) := by
  classical
  let : Algebra.QuasiFiniteAt k[X] q.asIdeal :=
    Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber q hiso
  let : Module.IsTorsionFree k[X] (Localization.AtPrime q.asIdeal) :=
    atPrime_torsionFree_of_parameter q.asIdeal hzero hreg
  exact free_principal_model k[X] q.asIdeal

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
