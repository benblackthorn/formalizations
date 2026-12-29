module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Spectrum.Prime.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Reading

open PrimeSpectrum

/-- Affine line over the complex numbers as a prime spectrum. -/
abbrev Line := PrimeSpectrum (Polynomial ℂ)

/-- The closed point evaluating at the specified complex number. -/
noncomputable abbrev spot (z : ℂ) : Line :=
  ⟨RingHom.ker (Polynomial.aeval z : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom,
    RingHom.ker_isPrime (Polynomial.aeval z : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom⟩

/-- Complex parameters whose corresponding points lie in the given set. -/
noncomputable abbrev physical (T : Set Line) := spot ⁻¹' T

variable {J H : Type}

/-- Polynomial substitution map induced by the selected polynomial. -/
noncomputable abbrev pull (p : MvPolynomial J ℂ) :
    Polynomial ℂ →+* MvPolynomial J ℂ :=
  (Polynomial.aeval p : Polynomial ℂ →ₐ[ℂ] MvPolynomial J ℂ).toRingHom

/-- Simultaneous complex zeros of a polynomial family. -/
abbrev zeros (F : H → MvPolynomial J ℂ) :=
  {x : J → ℂ | ∀ h, MvPolynomial.aeval x (F h) = 0}

/-- Values of the given polynomial on those simultaneous zeros. -/
noncomputable abbrev values (F : H → MvPolynomial J ℂ) (p : MvPolynomial J ℂ) :=
  (fun x => MvPolynomial.aeval x p) '' zeros F

/-- A polynomial with bounded image on a complex algebraic set has finite image. -/
@[expose] def boundedImage : Prop :=
  ∀ {J H : Type} [Finite J] [Finite H] (F : H → MvPolynomial J ℂ)
    (p : MvPolynomial J ℂ) (R : ℝ),
    (∀ x ∈ zeros F, ‖MvPolynomial.aeval x p‖ ≤ R) → (values F p).Finite

end Legendre.Kary.Signed.Laurent.FourierNewton.Reading
