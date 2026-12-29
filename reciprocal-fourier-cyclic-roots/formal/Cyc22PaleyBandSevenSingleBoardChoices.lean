module

public import Cyc22PaleyBandSevenSingleBoardInverse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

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

namespace Board

/-- The image is constructed only from the proved abstract options,
not by filtering the set of all field subsets. -/
@[expose] def choices (t : Parity.Kind) : Finset Keys :=
  (book t).image (restore (spots t))

variable {t : Parity.Kind} {K N : Keys}

theorem choices_iff :
    N ∈ choices t ↔ (N.card = 2 ∨ N.card = 3) ∧ Disjoint (panel t).points N ∧
      Pays t N := by
  have hc := clean_of_seven (spot_count t)
  rw [choices,Finset.mem_image]
  constructor
  · rintro ⟨m,hm,rfl⟩
    have h := mark_restore hc (book_iff.mp hm).1
    have hs := restore_sub (spots t) m
    obtain ⟨hn,hp⟩ := (mark_iff hs).mp (h.symm ▸ hm)
    exact ⟨hn,subset_spots.mp hs,hp⟩
  · rintro ⟨hn,hd,hp⟩
    have hs := subset_spots.mpr hd
    exact ⟨_,(mark_iff hs).mpr ⟨hn,hp⟩,restore_mark hc hs⟩

theorem choices_card (t : Parity.Kind) :
    (choices t).card = if t = .gap then 9 else 4 := by
  rw [choices,Finset.card_image_iff.mpr,book_card]
  intro m hm n hn hmn
  have hc := clean_of_seven (spot_count t)
  exact (mark_restore hc (book_iff.mp hm).1).symm.trans
    ((congrArg (mark (spots t)) hmn).trans (mark_restore hc (book_iff.mp hn).1))

theorem chart_iff (q : C22ProjectiveRoot) (h : Half K) (hk : K.card = 5) (i : Index) :
    N ∈ choices (frameType i) ↔ Carrier i K N ∧ Circuit q K (holes i) N := by
  rw [choices_iff,holes,half_iff q h hk]
  exact ⟨fun g => ⟨⟨hk,half_nonzero h,g.1,g.2.1⟩,g.2.2⟩,
    fun g => ⟨g.1.small,g.1.apart,g.2⟩⟩

end Board

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
