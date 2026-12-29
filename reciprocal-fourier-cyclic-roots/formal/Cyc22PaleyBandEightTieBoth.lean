module

public import Cyc22PaleyBandEightTieCrossed

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

variable {q : C22ProjectiveRoot} {K H N : Keys} {s u v z : F}

/-- Offset row condition using a punctured level or the exceptional set. -/
abbrev OffsetRow (s : F) (K : Keys) (u v : F) : Prop :=
  K = removeFifth (-s) ∨ (K = exceptional s ∧ v = -u)

theorem marks_shape (hs : s ≠ 0) (d : Opposed u v) (hk : OffsetRow s K u v) (z : F) :
    Tableau K (move z (holes u v)) (move z (removeFifth v)) := by
  refine ⟨?_,?_,by rw [move_card,d.hole_size],by rw [move_card,gap_card d.neg],
    move_apart d.separate⟩
  · rcases hk with rfl|⟨rfl,_⟩
    · exact gap_card (neg_ne_zero.mpr hs)
    · exact exceptional_card hs
  · rcases hk with rfl|⟨rfl,_⟩
    · exact gap_live (neg_ne_zero.mpr hs)
    · exact exceptional_live hs

theorem marks_sum (hs : s ≠ 0) (hk : OffsetRow s K u v) : ∑ t ∈ K, t = s := by
  rcases hk with rfl|⟨rfl,_⟩
  · rw [gap_sum (neg_ne_zero.mpr hs),neg_neg]
  · exact exceptional_sum hs

theorem marks_suffice (q : C22ProjectiveRoot) (hs : s ≠ 0)
    (d : Opposed u v) (hk : OffsetRow s K u v) (z : F) :
    Circuit q K (move z (holes u v)) (move z (removeFifth v)) := by
  apply (translate_iff q z).mpr
  rcases hk with rfl|⟨rfl,rfl⟩
  · exact fill_level q d (neg_ne_zero.mpr hs)
  · exact fill_exception q d.pos hs

theorem literal_offset (q : C22ProjectiveRoot) (K H N : Keys) :
    Tableau K H N ∧ Circuit q K H N ∧ (∑ t ∈ K, t) ≠ 0 ↔
      ∃ s z u v : F, s ≠ 0 ∧ Opposed u v ∧ H = move z (holes u v) ∧
        N = move z (removeFifth v) ∧ OffsetRow s K u v := by
  constructor
  · exact fun h => tie_offset_necessary h.1 h.2.1 h.2.2
  · rintro ⟨t,y,x,w,ht,hd,rfl,rfl,hk⟩
    exact ⟨marks_shape ht hd hk y,marks_suffice q ht hd hk y,
      by rw [marks_sum ht hk]; exact ht⟩

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
