module

public import Mathlib.RingTheory.Localization.Ideal
public import RFSVRungsPrefix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Clear all denominators, including an extra factor that witnesses ideal
membership. Regularity is needed only before localization. -/
theorem local_regular_mod (M : Submonoid R) [IsLocalization M S]
    (I : Ideal R) (x : R) (hx : ∀ a, x * a ∈ I → a ∈ I)
    (y : S) (hy : algebraMap R S x * y ∈ I.map (algebraMap R S)) :
    y ∈ I.map (algebraMap R S) := by
  obtain ⟨z, s, rfl⟩ := IsLocalization.exists_mk'_eq M y
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mem_map_algebraMap_iff M] at hy
  rw [IsLocalization.mk'_mem_map_algebraMap_iff M]
  obtain ⟨u, hu, hmem⟩ := hy
  refine ⟨u, hu, hx _ ?_⟩
  rwa [mul_left_comm]

theorem local_regular (M : Submonoid R) [IsLocalization M S]
    (x : R) (hx : ∀ a, x * a = 0 → a = 0)
    (y : S) (hy : algebraMap R S x * y = 0) : y = 0 := by
  have hz : ∀ a, x * a ∈ (⊥ : Ideal R) → a ∈ (⊥ : Ideal R) := by
    simpa only [Ideal.mem_bot] using hx
  have hm : algebraMap R S x * y ∈ (⊥ : Ideal R).map (algebraMap R S) := by
    rw [Ideal.map_bot, Ideal.mem_bot]
    exact hy
  simpa only [Ideal.map_bot, Ideal.mem_bot] using local_regular_mod M ⊥ x hz y hm

theorem local_initial_regular (M : Submonoid R) [IsLocalization M S]
    (t : R) (h : ℕ → R) (j : ℕ)
    (hr : ∀ x, h j * x ∈ initialIdeal t h j → x ∈ initialIdeal t h j)
    (y : S) (hy : (algebraMap R S ∘ h) j * y ∈
      initialIdeal (algebraMap R S t) (algebraMap R S ∘ h) j) :
    y ∈ initialIdeal (algebraMap R S t) (algebraMap R S ∘ h) j := by
  rw [← initial_map] at hy ⊢
  exact local_regular_mod M _ (h j) hr _ hy

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
