module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

/-- A maximal prime which is also minimal over the fibre ideal is isolated
in every subset of the fibre through it. Remaining components may have any
dimension. -/
theorem open_mark (q : PrimeSpectrum A) (Z : Set (PrimeSpectrum A)) (hq : q ∈ Z)
    (I : Ideal A) (hZ : ∀ z ∈ Z, I ≤ z.asIdeal) (hmax : q.asIdeal.IsMaximal)
    (hmin : ∀ P : Ideal A, P.IsPrime → I ≤ P → P ≤ q.asIdeal → P = q.asIdeal) :
    IsOpen (X := Z) {⟨q, hq⟩} := by
  let T := {P ∈ I.minimalPrimes | P ≠ q.asIdeal}
  let bad := ⋃ P ∈ T, PrimeSpectrum.zeroLocus (P : Set A)
  have hf : T.Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing A I).subset (fun _ h => h.1)
  have hc : IsClosed bad :=
    hf.isClosed_biUnion (fun P _ => PrimeSpectrum.isClosed_zeroLocus (P : Set A))
  have hq' : q ∉ bad := by
    intro h
    obtain ⟨P, h⟩ := Set.mem_iUnion.mp h
    obtain ⟨hP, hPQ⟩ := Set.mem_iUnion.mp h
    exact hP.2 (hmin P hP.1.1.1 hP.1.1.2 hPQ)
  have eq : ({⟨q, hq⟩} : Set Z) = (Subtype.val : Z → PrimeSpectrum A) ⁻¹' badᶜ := by
    ext z
    constructor
    · intro hs
      have he : z = ⟨q, hq⟩ := hs
      subst z
      exact hq'
    · intro hz
      change z.1 ∉ bad at hz
      obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le (hZ z.1 z.2)
      have he : P = q.asIdeal := by
        by_contra hn
        have hh : P ∈ T := ⟨hP, hn⟩
        exact hz (Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hh, hle⟩⟩)
      rw [he] at hle
      apply Set.mem_singleton_iff.mpr
      apply Subtype.ext
      exact PrimeSpectrum.ext (hmax.eq_of_le z.1.isPrime.ne_top hle).symm
  rw [eq]
  exact hc.isOpen_compl.preimage continuous_subtypeVal

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
