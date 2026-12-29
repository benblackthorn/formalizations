module

public import Cyc22PaleyBandSevenSingleOffsets
import Mathlib.Data.Finset.Prod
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

/-- Fifth-power halves paired with the permitted board choices. -/
@[expose] def ordinary (i : Index) : Finset (Keys × Keys) :=
  halves ×ˢ Board.choices (frameType i)

/-- Additional offset pairs reserved for gap frames. -/
@[expose] def extra (i : Index) : Finset (Keys × Keys) :=
  if frameType i = .gap then offsets ×ˢ {centralThree} else ∅

/-- Ordinary and extra pairs allowed for a frame code. -/
@[expose] def sheets (i : Index) := ordinary i ∪ extra i

variable {i : Index} {K N : Keys}

theorem ordinary_iff :
    (K,N) ∈ ordinary i ↔ K ∈ halves ∧ N ∈ Board.choices (frameType i) :=
  Finset.mem_product

theorem extra_iff :
    (K,N) ∈ extra i ↔ frameType i = .gap ∧ K ∈ offsets ∧ N = centralThree := by
  by_cases h : frameType i = .gap <;> simp [extra,h]
  exact fun _ => eq_comm

theorem separate (i : Index) : Disjoint (ordinary i) (extra i) := by
  refine Finset.disjoint_left.mpr ?_
  rintro ⟨K,N⟩ h h'
  exact no_double_charge (ordinary_iff.mp h).1 (extra_iff.mp h').2.1

/-- No assumption of representability from coefficient data: the
first branch uses the exact half iff, the second the offset converse. -/
theorem sheets_iff (q : C22ProjectiveRoot) :
    (K,N) ∈ sheets i ↔ Carrier i K N ∧ Circuit q K (holes i) N := by
  rw [sheets,Finset.mem_union,ordinary_iff,extra_iff]
  constructor
  · rintro (⟨hk,hn⟩|⟨hi,hk,rfl⟩)
    · exact (Board.chart_iff q (half_iff_mem.mp hk) (half_size hk) i).mp hn
    · obtain ⟨s,hs,h⟩ := offsets_iff.mp hk
      rw [(orbit_iff hs).mp h]
      refine ⟨gap_carrier hs hi,?_⟩
      rw [holes,hi]
      exact gap_circuit q hs
  · rintro ⟨g,v⟩
    obtain ⟨hm,hh|⟨h₁,hk⟩⟩ := carrier_split g v
    · exact .inl ⟨half_iff_mem.mpr hh,(Board.chart_iff q hh g.five i).mpr ⟨g,v⟩⟩
    · obtain ⟨hi,hn⟩ := offset_sign g hm h₁
      exact .inr ⟨hi,offsets_iff.mpr hk,hn⟩

theorem ordinary_count (i : Index) :
    (ordinary i).card = if frameType i = .gap then 18 else 8 := by
  rw [ordinary,Finset.card_product,halves_card,Board.choices_card]
  by_cases h : frameType i = .gap <;> simp [h]

theorem extra_count (i : Index) :
    (extra i).card = if frameType i = .gap then 10 else 0 := by
  by_cases h : frameType i = .gap <;> simp [extra,h,offsets_card]

end Count

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
