module

public import Mathlib.RingTheory.Localization.AtPrime.Basic

public section

/-! Extension of a residue map to the localization at its kernel. The base domain injects into
the localization; this is not a quotient setting the kernel elements to zero. No particular
residue map, cyclotomic integer model, or determinant is constructed here. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic14Cut

private theorem residue_units_on_primeCompl {R F : Type*} [CommRing R] [Field F]
    (P : Ideal R) [P.IsPrime] (ρ : R →+* F) (hKer : RingHom.ker ρ = P)
    (d : P.primeCompl) : IsUnit (ρ d) := by
  apply isUnit_iff_ne_zero.mpr
  intro hZero
  have hMem : (d : R) ∈ RingHom.ker ρ := RingHom.mem_ker.mpr hZero
  rw [hKer] at hMem
  exact (Ideal.mem_primeCompl_iff.mp d.property) hMem

/-- The residue lift supplied by the localization universal property,
without choosing a generator for the prime ideal. -/
def atPrimeResidueLift {R F : Type*} [CommRing R] [Field F]
    (P : Ideal R) [P.IsPrime] (ρ : R →+* F) (hKer : RingHom.ker ρ = P) :
    Localization.AtPrime P →+* F :=
  IsLocalization.lift (M := P.primeCompl) (S := Localization.AtPrime P)
    (g := ρ) (residue_units_on_primeCompl P ρ hKer)

/-- Readback at the base ring, the exact denominator-unit criterion, and
faithful inclusion of the source domain. In particular a nonzero element
of P is not killed in the localization even though its residue is zero. -/
theorem atPrimeResidueLift_spec {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    (P : Ideal R) [P.IsPrime] (ρ : R →+* F) (hKer : RingHom.ker ρ = P) :
    (∀ x : R, atPrimeResidueLift P ρ hKer (algebraMap R (Localization.AtPrime P) x) = ρ x) ∧
      (∀ d : R, IsUnit (algebraMap R (Localization.AtPrime P) d) ↔ ρ d ≠ 0) ∧
      Function.Injective (algebraMap R (Localization.AtPrime P)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    unfold atPrimeResidueLift
    exact IsLocalization.lift_eq _ x
  · intro d
    refine (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P d).trans ?_
    rw [Ideal.mem_primeCompl_iff, ← hKer, RingHom.mem_ker]
  · exact IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors

end Legendre.Kary.Signed.Cyclic14Cut

end
