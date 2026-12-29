module

public import Cyc22PaleyBandSevenSingleContact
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

variable {q : C22ProjectiveRoot} {T : Masks}

/-- The full positive branch, not its complement and not a transpose. -/
@[expose] def populated (q : C22ProjectiveRoot) :=
  (positiveSites q 7 7).filter fun T => majority T.1 = 6

theorem no_row (h : T ∈ populated q) : T ∉ byRow q := by
  intro hr
  have hu := (Finset.mem_filter.mp h).2
  have hm := (row_reverse hr).1
  omega

theorem full_partition (q : C22ProjectiveRoot) :
    populated q = tenShadow q ∪ (remaining q).filter (fun T => majority T.1 = 6) := by
  ext T
  rw [Finset.mem_union,shadow_iff]
  constructor
  · intro h
    obtain ⟨hp,hm⟩ := Finset.mem_filter.mp h
    have hv : BandVisit T := (six_orientation hp hm).1
    rw [partition_labels q] at hp
    rcases Finset.mem_union.mp hp with hr|ht
    · exact .inl ⟨(Finset.mem_union.mp hr).resolve_right (no_row h),hm⟩
    · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht,hv⟩,hm⟩)
  · rintro (⟨h,hm⟩|h')
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,hm⟩
    · obtain ⟨h,hm⟩ := Finset.mem_filter.mp h'
      have ht := (Finset.mem_filter.mp h).1
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hm⟩

theorem disjoint_shadow (q : C22ProjectiveRoot) :
    Disjoint (tenShadow q) ((remaining q).filter (fun T => majority T.1 = 6)) := by
  refine Finset.disjoint_left.mpr fun T h g => ?_
  obtain ⟨hp,hc⟩ := Finset.mem_filter.mp h
  have ht := (Finset.mem_filter.mp (Finset.mem_filter.mp g).1).1
  have he := (Finset.mem_filter.mp ht).2
  have hv := (mem_shape.mp (Finset.mem_filter.mp hp).1).2
  rw [he] at hc
  omega

theorem exact_subtraction (q : C22ProjectiveRoot) :
    (populated q).card =
      116160 + ((remaining q).filter (fun T => majority T.1 = 6)).card := by
  rw [full_partition q,Finset.card_union_of_disjoint (disjoint_shadow q),shadow_count]

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
