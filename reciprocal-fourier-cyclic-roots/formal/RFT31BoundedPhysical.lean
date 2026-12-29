module

public import RFT31BoundedStatement
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Analysis.Complex.Polynomial.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Reading

open PrimeSpectrum

variable {J H : Type} {F : H → MvPolynomial J ℂ} {p : MvPolynomial J ℂ}

/-- Evaluation primes in the ambient polynomial ring. -/
noncomputable abbrev atValue (x : J → ℂ) : PrimeSpectrum (MvPolynomial J ℂ) :=
  ⟨RingHom.ker (MvPolynomial.aeval x : MvPolynomial J ℂ →ₐ[ℂ] ℂ).toRingHom,
    RingHom.ker_isPrime (MvPolynomial.aeval x : MvPolynomial J ℂ →ₐ[ℂ] ℂ).toRingHom⟩

theorem enters (x : J → ℂ) (hx : x ∈ zeros F) :
    atValue x ∈ zeroLocus (Set.range F) := by
  rw [mem_zeroLocus]
  rintro _ ⟨h,rfl⟩
  exact hx h

theorem spotMap (x : J → ℂ) (p : MvPolynomial J ℂ) :
    comap (pull p) (atValue x) = spot (MvPolynomial.aeval x p) := by
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro r
  change MvPolynomial.aeval x (Polynomial.aeval p r) = 0 ↔
    Polynomial.aeval (MvPolynomial.aeval x p) r = 0
  rw [Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) p r]

theorem lands [Finite J] {q : PrimeSpectrum (MvPolynomial J ℂ)}
    (hq : q ∈ zeroLocus (Set.range F)) {z : ℂ} (hz : comap (pull p) q = spot z) :
    z ∈ values F p := by
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
  obtain ⟨x,rfl⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hm
  refine ⟨x,?_,?_⟩
  · intro h
    apply (MvPolynomial.mem_vanishingIdeal_singleton_iff x _).mp
    exact hle ((mem_zeroLocus q _).mp hq ⟨h,rfl⟩)
  have hp : Polynomial.X - Polynomial.C z ∈ (comap (pull p) q).asIdeal := by
    rw [hz]
    change Polynomial.eval z (Polynomial.X - Polynomial.C z) = 0
    simp
  have hh := (MvPolynomial.mem_vanishingIdeal_singleton_iff x _).mp (hle
    (show pull p (Polynomial.X - Polynomial.C z) ∈ q.asIdeal from hp))
  change MvPolynomial.aeval x (Polynomial.aeval p (Polynomial.X - Polynomial.C z)) = 0 at hh
  rw [← Polynomial.aeval_algHom_apply (MvPolynomial.aeval x) p] at hh
  change Polynomial.eval (MvPolynomial.aeval x p) (Polynomial.X - Polynomial.C z) = 0 at hh
  simpa only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_eq_zero] using hh

theorem exactImage [Finite J] :
    values F p = physical (comap (pull p) '' zeroLocus (Set.range F)) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨atValue x,enters x hx,spotMap x p⟩
  · rintro ⟨q,hq,he⟩
    exact lands hq he

end Legendre.Kary.Signed.Laurent.FourierNewton.Reading
