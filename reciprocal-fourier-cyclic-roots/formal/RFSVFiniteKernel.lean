module

public import RFSVSpecialCharacter
public import RFSVTubeExtension
public import Mathlib.RingTheory.Artinian.Module

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

open Special

variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem characters_injective :
    Function.Injective (charPoint : (A →ₐ[ℂ] ℂ) → PrimeSpectrum A) := by
  intro χ ψ he
  apply AlgHom.ext
  intro x
  have hx : x - algebraMap ℂ A (χ x) ∈ (charPoint χ).asIdeal := by
    change χ (x - algebraMap ℂ A (χ x)) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [he] at hx
  change ψ (x - algebraMap ℂ A (χ x)) = 0 at hx
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply] at hx
  exact (sub_eq_zero.mp hx).symm

variable [Module.Finite ℂ A]

theorem characters_onto :
    Function.Surjective (charPoint : (A →ₐ[ℂ] ℂ) → PrimeSpectrum A) := by
  let : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  intro p
  have hm : p.asIdeal.IsMaximal := IsArtinianRing.isMaximal_of_isPrime p.asIdeal
  obtain ⟨χ, hχ⟩ := Tube.character_at_maximal p.asIdeal
  refine ⟨χ, PrimeSpectrum.ext ?_⟩
  exact (hm.eq_of_le (charPoint χ).isPrime.ne_top (fun x hx => hχ x hx)).symm

theorem characters_finite : Finite (A →ₐ[ℂ] ℂ) := by
  let : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  exact Finite.of_injective charPoint characters_injective

/-- Character readings see exactly whether a power dies. -/
theorem power_zero (x : A) (h : ∀ χ : A →ₐ[ℂ] ℂ, χ x = 0) :
    ∃ n : ℕ, x ^ n = 0 := by
  have hr : x ∈ (⊥ : Ideal A).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro I ⟨_, hI⟩
    obtain ⟨χ, hχ⟩ := characters_onto (A := A) ⟨I, hI⟩
    have he : (charPoint χ).asIdeal = I := congrArg PrimeSpectrum.asIdeal hχ
    rw [← he]
    exact h χ
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hr
  exact ⟨n, Ideal.mem_bot.mp hn⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
