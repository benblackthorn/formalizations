module

public import RFSVTubeMark
import RFSVTubeIsolate
public import RFSVTubeMinimalPoint

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

open Polynomial Koszul

variable {A ι : Type*} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  [Fintype ι]

/-- Euclidean isolation at the complex character implies scheme-topological
isolation in the fibre. The other components need not be finite. -/
theorem euclidean_to_fibre (q : PrimeSpectrum A) (χ₀ : A →ₐ[ℂ] ℂ)
    (he : RingHom.ker χ₀.toRingHom = q.asIdeal) (ρ : ℂ[X] →+* A) (ht : χ₀ (ρ X) = 0)
    (x : ι → A) (O : Set (ι → ℂ)) (ho : IsOpen O) (hp : (fun i => χ₀ (x i)) ∈ O)
    (hi : ∀ χ : A →ₐ[ℂ] ℂ, χ (ρ X) = 0 → (fun i => χ (x i)) ∈ O → χ = χ₀) :
    IsOpen (X := PrimeSpectrum.comap ρ ⁻¹' {q.comap ρ}) {⟨q, rfl⟩} := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  refine open_mark q (PrimeSpectrum.comap ρ ⁻¹' {q.comap ρ}) rfl (Ideal.span {ρ X}) ?_ ?_ ?_
  · intro z hz
    have e : z.comap ρ = q.comap ρ := hz
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change X ∈ (z.comap ρ).asIdeal
    rw [e]
    change ρ X ∈ q.asIdeal
    rw [← he, RingHom.mem_ker]
    exact ht
  · rw [← he]
    apply RingHom.ker_isMaximal_of_surjective
    exact fun z => ⟨algebraMap ℂ A z, χ₀.commutes z⟩
  · intro P hP htP hle
    let : P.IsPrime := hP
    rw [← he] at hle ⊢
    exact isolated_prime χ₀ x O ho hp (ρ X) hi P ((Ideal.span_singleton_le_iff_mem _).mp htP) hle

private theorem via_mark [Algebra ℂ[X] A] (q : PrimeSpectrum A) (χ₀ : A →ₐ[ℂ] ℂ)
    (he : RingHom.ker χ₀.toRingHom = q.asIdeal) (t : A)
    (ht : algebraMap ℂ[X] A X = t) (hz : χ₀ t = 0)
    (x : ι → A) (O : Set (ι → ℂ)) (ho : IsOpen O) (hp : (fun i => χ₀ (x i)) ∈ O)
    (hi : ∀ χ : A →ₐ[ℂ] ℂ, χ t = 0 → (fun i => χ (x i)) ∈ O → χ = χ₀) :
    isolatedFibre (k := ℂ) (B := A) q := by
  subst t
  exact euclidean_to_fibre q χ₀ he (algebraMap ℂ[X] A) hz x O ho hp hi

theorem perturbation_isolated (F H : ι → MvPolynomial ι ℂ) (p : ι → ℂ)
    (O : Set (ι → ℂ)) (ho : IsOpen O) (hp : p ∈ O)
    (hz : ∀ i, MvPolynomial.eval p (F i) = 0)
    (hi : ∀ q ∈ O, (∀ i, MvPolynomial.eval q (F i) = 0) → q = p) :
    specialIsolated F H p hz := by
  apply (specialIsolated_iff F H p hz).mpr
  have hmem : (fun i => markedCharacter F H p hz (coord (equations F H) i)) ∈ O := by
    rwa [marked_coordinates]
  exact via_mark (A := MvPolynomial ι ℂ[X] ⧸ equations F H)
    (specialPoint F H p hz) (markedCharacter F H p hz) (marked_kernel F H p hz)
    (param (equations F H)) rfl (marked_parameter F H p hz)
    (coord (equations F H)) O ho hmem (marked_unique F H p hz O hi)

/-- The original local root hypotheses, with arbitrary H, now produce the
principal free model. No scheme-isolation or regularity premise remains. -/
theorem perturbation_model_of_unique (F H : ι → MvPolynomial ι ℂ) (p : ι → ℂ)
    (O : Set (ι → ℂ)) (ho : IsOpen O) (hp : p ∈ O)
    (hz : ∀ i, MvPolynomial.eval p (F i) = 0)
    (hi : ∀ q ∈ O, (∀ i, MvPolynomial.eval q (F i) = 0) → q = p) :
    Nonempty (FreePrincipalModel ℂ[X] (A := MvPolynomial ι ℂ[X] ⧸ equations F H)
      (specialPoint F H p hz).asIdeal) :=
  perturbation_free_model F H p hz (perturbation_isolated F H p O ho hp hz hi)

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
