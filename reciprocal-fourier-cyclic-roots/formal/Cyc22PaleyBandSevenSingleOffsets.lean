module

public import Cyc22PaleyBandSevenSingleTwoHalves
public import Cyc22PaleyBandSevenSingleBetaPositive
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Count

open Reciprocal

/-- Orbit sets obtained from nonzero dilations of the reciprocal tail. -/
@[expose] def offsets : Finset Keys := (Finset.univ.erase (0 : F)).image orbit

variable {K : Keys}

theorem offsets_iff : K ∈ offsets ↔ Offset K := by
  rw [offsets,Finset.mem_image]
  constructor
  · rintro ⟨s,hs,rfl⟩
    have hv := (Finset.mem_erase.mp hs).1
    exact ⟨s,hv,(orbit_iff hv).mpr rfl⟩
  · rintro ⟨s,hs,hk⟩
    exact ⟨s,Finset.mem_erase.mpr ⟨hs,Finset.mem_univ _⟩,((orbit_iff hs).mp hk).symm⟩

theorem no_double_charge (h : K ∈ halves) (h' : K ∈ offsets) : False := by
  obtain ⟨s,hs,he⟩ := offsets_iff.mp h'
  rw [(orbit_iff hs).mp he] at h
  exact not_half hs (half_iff_mem.mp h)

theorem offsets_card : offsets.card = 10 := by
  have hi : Set.InjOn orbit (Finset.univ.erase (0 : F) : Finset F) :=
    fun _ hs _ ht => orbit_distinct (Finset.mem_erase.mp hs).1 (Finset.mem_erase.mp ht).1
  rw [offsets,Finset.card_image_iff.mpr hi,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]

end Count

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
