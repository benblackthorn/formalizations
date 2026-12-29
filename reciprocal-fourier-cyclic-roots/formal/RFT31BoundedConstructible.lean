module

public import RFT31BoundedLine
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.FinitePresentation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Reading

open PrimeSpectrum Topology

variable {J H : Type} {F : H → MvPolynomial J ℂ} {p : MvPolynomial J ℂ}

/-- Constructible readings on the affine line are finite if bounded. -/
theorem finitePhysical {T : Set Line} (ht : IsConstructible T) (B : ℝ) :
    (∀ z ∈ physical T, ‖z‖ ≤ B) → (physical T).Finite := by
  induction T, ht using IsConstructible.induction_of_isTopologicalBasis
      _ (isTopologicalBasis_basic_opens (R := Polynomial ℂ)) with
  | isCompact_basis i => exact isCompact_basicOpen _
  | sdiff i s _ => exact basicPiece i s B
  | union s _ t _ hs ht =>
    intro h
    exact (hs (fun z hz => h z (Or.inl hz))).union (ht (fun z hz => h z (Or.inr hz)))

theorem presented [Finite J] : (pull p).FinitePresentation := by
  have he : (pull p).comp (algebraMap ℂ (Polynomial ℂ)) =
      algebraMap ℂ (MvPolynomial J ℂ) := by
    apply RingHom.ext
    intro c
    exact (Polynomial.aeval p : Polynomial ℂ →ₐ[ℂ] MvPolynomial J ℂ).commutes c
  apply RingHom.FinitePresentation.of_finiteType.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (Polynomial ℂ))
  rw [he, RingHom.finiteType_algebraMap]
  infer_instance

theorem constructible [Finite J] [Finite H] (p : MvPolynomial J ℂ)
    (F : H → MvPolynomial J ℂ) :
    IsConstructible (comap (pull p) '' zeroLocus (Set.range F)) := by
  apply isConstructible_comap_image presented
  rw [← isConstructible_compl]
  exact (isRetrocompact_zeroLocus_compl (Set.finite_range F)).isConstructible
    (isClosed_zeroLocus _).isOpen_compl

end Legendre.Kary.Signed.Laurent.FourierNewton.Reading
