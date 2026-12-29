module

public import Cyc22PaleyBandSevenOrder
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

/-- Strictly directed tight labels are defined by the actual support,
not by throwing away a target number of examples. -/
@[expose] def remaining (q : C22ProjectiveRoot) := (tight q).filter BandVisit

theorem column_forward (q : C22ProjectiveRoot) :
    ((byColumn q).filter BandVisit).card = 309760 := by
  have h := Finset.card_filter_add_card_filter_not (s := byColumn q) BandVisit
  have hb := backwards_count q
  unfold backwards at hb
  rw [hb,column_count] at h
  omega

theorem filter_split (q : C22ProjectiveRoot) :
    forward q = (byColumn q).filter BandVisit ∪ remaining q := by
  ext T
  simp only [forward,remaining,Finset.mem_filter,Finset.mem_union]
  constructor
  · rintro ⟨ht,hv⟩
    rw [partition_labels q] at ht
    rcases Finset.mem_union.mp ht with h|h
    · rcases Finset.mem_union.mp h with hc|hr
      · exact .inl ⟨hc,hv⟩
      · exact ((row_reverse hr).2.2.2 hv).elim
    · exact .inr ⟨h,hv⟩
  · rintro (⟨hc,hv⟩|⟨hr,hv⟩)
    · exact ⟨(Finset.mem_filter.mp hc).1,hv⟩
    · exact ⟨(Finset.mem_filter.mp hr).1,hv⟩

theorem forward_count (q : C22ProjectiveRoot) :
    (forward q).card = 309760 + (remaining q).card := by
  have h : Disjoint ((byColumn q).filter BandVisit) (remaining q) := by
    apply Finset.disjoint_left.mpr
    intro T hc hr
    obtain ⟨ht,hg⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
    have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    have hv := (mem_shape.mp (Finset.mem_filter.mp ht).1).2
    rw [he] at hg
    omega
  rw [filter_split q,Finset.card_union_of_disjoint h,column_forward q]

theorem weighted_remaining (q : C22ProjectiveRoot) :
    bandTotal 7 = 2 * (309760 + ((remaining q).card : ℤ)) := by
  rw [weighted q,forward_count]
  omega

/-- A reformulation of the seven field, not a proof of its right side. -/
theorem seventh_iff (q : C22ProjectiveRoot) :
    bandTotal 7 = 1587520 ↔ (remaining q).card = 484000 := by
  rw [weighted_remaining q]
  omega

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
