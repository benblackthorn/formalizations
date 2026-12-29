module

public import Cyc22PaleyAdjacentInput
public import Cyc22ReversePaleyOrient
public import Cyc22ReverseEndpoint
import Cyc22ReversePaleyBranch
import Cyc22ReverseMirrorCount
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open scoped Classical

/-- Disjoint partition on the original ordered filter, conditional only on the
    one-overlap exclusion. The mirror mass is independently supplied. -/
theorem reverse_budget (q : C22ProjectiveRoot)
    (no_overlap : ∀ {U V : Shore},
      (U,V) ∈ ((other q).filter fun p => ¬ 6 < majority p.1) → doubles U ≠ 1) :
    ((other q).filter fun p => ¬ 6 < majority p.1).card = 12100 +
      (((other q).filter fun p => ¬ 6 < majority p.1).filter
        fun p => Paley.paleyRows p.1 ∧ majority p.2 = 8).card +
      (((other q).filter fun p => ¬ 6 < majority p.1).filter
        fun p => Paley.paleyRows p.1 ∧ majority p.2 = 7).card := by
  let S := (other q).filter fun p => ¬ 6 < majority p.1
  let M := S.filter fun p => Mirror.symmetricRows p.1
  let E := S.filter fun p => Paley.paleyRows p.1 ∧ majority p.2 = 8
  let J := S.filter fun p => Paley.paleyRows p.1 ∧ majority p.2 = 7
  have cover : S = (M ∪ E) ∪ J := by
    apply Finset.ext
    rintro ⟨U,V⟩
    constructor
    · intro hp
      rcases (reverse_split (q:=q) (U:=U) (V:=V) hp).2.2 with
        ⟨_,hv,hu⟩ | ⟨hd,_⟩
      · rcases Paley.paley_case hu with hm | ht
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (Finset.mem_filter.mpr ⟨hp,hm⟩))))
        · rcases hv with h8 | h7
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
              (Or.inr (Finset.mem_filter.mpr ⟨hp,ht,h8⟩))))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp,ht,h7⟩))
      · exact False.elim (no_overlap (U:=U) (V:=V) hp hd)
    · intro h
      rcases Finset.mem_union.mp h with hme | hj
      · rcases Finset.mem_union.mp hme with hm | he
        · exact (Finset.mem_filter.mp hm).1
        · exact (Finset.mem_filter.mp he).1
      · exact (Finset.mem_filter.mp hj).1
  have me : Disjoint M E := by
    apply Finset.disjoint_left.mpr
    intro p hm he
    exact Paley.not_symmetric (Finset.mem_filter.mp he).2.1 (Finset.mem_filter.mp hm).2
  have mj : Disjoint (M ∪ E) J := by
    apply Finset.disjoint_left.mpr
    intro p h hj
    obtain ⟨_,ht,h7⟩ := Finset.mem_filter.mp hj
    rcases Finset.mem_union.mp h with hm | he
    · exact Paley.not_symmetric ht (Finset.mem_filter.mp hm).2
    · have h8 := (Finset.mem_filter.mp he).2.2
      exact (by decide : (8:ℕ) ≠ 7) (h8.symm.trans h7)
  calc
    S.card = ((M ∪ E) ∪ J).card := congrArg Finset.card cover
    _ = M.card + E.card + J.card := by
      rw [Finset.card_union_of_disjoint mj,Finset.card_union_of_disjoint me]
    _ = _ := congrArg (fun m : ℕ => m + E.card + J.card) (Mirror.symmetric_count q)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse
