module

public import RFSVFiniteKernel
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Algebra.Algebra.Tower

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

open Special

variable {A : Type*} [CommRing A] [Algebra ℂ A]

theorem germ_unit (χ : A →ₐ[ℂ] ℂ) (x : A) :
    IsUnit (germ χ x) ↔ χ x ≠ 0 := by
  let : (charPoint χ).asIdeal.IsPrime := (charPoint χ).isPrime
  exact IsLocalization.AtPrime.isUnit_to_map_iff (AtCharacter χ) (charPoint χ).asIdeal x

theorem residue_zero (χ : A →ₐ[ℂ] ℂ) (x : A) (h : germ χ x = 0) : χ x = 0 := by
  let : (charPoint χ).asIdeal.IsPrime := (charPoint χ).isPrime
  let : Nontrivial (AtCharacter χ) :=
    IsLocalization.AtPrime.nontrivial (AtCharacter χ) (charPoint χ).asIdeal
  by_contra hn
  exact ((germ_unit χ x).mpr hn).ne_zero h

theorem residue_one (χ : A →ₐ[ℂ] ℂ) (x : A) (h : germ χ x = 1) : χ x = 1 := by
  have hz := residue_zero χ (x - 1) (by rw [map_sub, map_one, h, sub_self])
  rw [map_sub, map_one, sub_eq_zero] at hz
  exact hz

/-- The actual local factors, indexed by characters rather than by a chosen
ordering of geometric points. In particular these are not residue fields. -/
theorem artin_product [Module.Finite ℂ A] :
    ∃ E : A ≃ₐ[ℂ] ((χ : A →ₐ[ℂ] ℂ) → AtCharacter χ),
      ∀ x χ, E x χ = germ χ x := by
  let : IsArtinianRing A := IsArtinianRing.of_finite ℂ A
  let : DiscreteTopology (PrimeSpectrum A) :=
    PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mpr
      ⟨inferInstance, .mk₀ fun I hI => (IsArtinianRing.isPrime_iff_isMaximal I).mp hI⟩
  let e : (A →ₐ[ℂ] ℂ) ≃ PrimeSpectrum A :=
    Equiv.ofBijective charPoint ⟨characters_injective, characters_onto⟩
  let L := fun p : PrimeSpectrum A => Localization.AtPrime p.asIdeal
  let a := (PrimeSpectrum.toPiLocalizationEquiv A).restrictScalars ℂ
  let b := (AlgEquiv.piCongrLeft ℂ L e).symm
  exact ⟨a.trans b, fun _ _ => rfl⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
