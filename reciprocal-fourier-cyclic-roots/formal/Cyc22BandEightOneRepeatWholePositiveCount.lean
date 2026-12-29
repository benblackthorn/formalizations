module

public import Cyc22BandEightOneRepeatDisjointExactCount
public import Cyc22BandEightOneRepeatNestedClosedCounts
public import Cyc22BandEightOneRepeatMixedParity

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open AdjFold.Twelve (opp)

/-- All original forward positive masks in the ordered (6,5) width-eight
one-column-repeat branch, before examining the actual row overlap. -/
@[expose] noncomputable def directedOneColumnRepeat65
    (q : C22ProjectiveRoot) : Finset (Shore × Shore) := by
  classical
  exact (positiveSites q 8 8).filter fun P =>
    P.1.card=8 ∧ P.2.card=8 ∧ doubles P.2=1 ∧
      ∃ α β : Fin 2, (keys P.1 α).card=6 ∧ (keys P.2 β).card=5

private theorem shortRowCard {U : Shore} (α : Fin 2) (width : U.card=8)
    (major : (keys U α).card=6) :
    (keys U (opp α)).card=2 := by
  have total := key_total U
  rw [width] at total
  rcases bits α with rfl | rfl
  · rw [major] at total
    rw [show opp (0 : Fin 2)=1 by decide]
    omega
  · rw [major] at total
    rw [show opp (1 : Fin 2)=0 by decide]
    omega

private theorem rowOverlapBound {U : Shore} (α : Fin 2) (width : U.card=8)
    (major : (keys U α).card=6) : doubles U≤2 := by
  rw [← oriented_keys_overlap U α]
  have inc : keys U α ∩ keys U (opp α) ⊆ keys U (opp α) :=
    Finset.inter_subset_right
  have e := Finset.card_le_card inc
  rw [shortRowCard α width major] at e
  exact e

theorem oneColumnRepeat_branches_disjoint (q : C22ProjectiveRoot) :
    Disjoint (directedDisjointOneRepeat q) (directedNestedOneRepeat q) := by
  classical
  apply Finset.disjoint_left.mpr
  intro P hD hN
  unfold directedDisjointOneRepeat at hD
  unfold directedNestedOneRepeat at hN
  have d0 := (Finset.mem_filter.mp hD).2.2.2.1
  have d2 := (Finset.mem_filter.mp hN).2.2.2.1
  omega

/-- Exact partition on actual overlap, not on normalized record names.
The mixed case is ruled out by the exact signed cofactor parity proof. -/
theorem directedOneColumnRepeat65_partition (q : C22ProjectiveRoot) :
    directedOneColumnRepeat65 q =
      directedDisjointOneRepeat q ∪ directedNestedOneRepeat q := by
  classical
  ext P
  rcases P with ⟨U,V⟩
  constructor
  · intro h
    unfold directedOneColumnRepeat65 at h
    obtain ⟨positive,widthU,widthV,dV,α,β,majorU,majorV⟩ := Finset.mem_filter.mp h
    have hh : doubles U ≤ 2 := rowOverlapBound α widthU majorU
    have ds : doubles U=0 ∨ doubles U=1 ∨ doubles U=2 := by omega
    rcases ds with d0 | d1 | d2
    · apply Finset.mem_union_left
      unfold directedDisjointOneRepeat
      exact Finset.mem_filter.mpr ⟨positive,widthU,widthV,d0,dV,α,β,majorU,majorV⟩
    · exact (no_mixed_positive_by_parity q positive α β
        widthU widthV majorU majorV d1 dV).elim
    · apply Finset.mem_union_right
      unfold directedNestedOneRepeat
      exact Finset.mem_filter.mpr ⟨positive,widthU,widthV,d2,dV,α,β,majorU,majorV⟩
  · intro either
    rcases Finset.mem_union.mp either with h | h
    · unfold directedDisjointOneRepeat at h
      obtain ⟨positive,widthU,widthV,_,dV,α,β,majorU,majorV⟩ := Finset.mem_filter.mp h
      unfold directedOneColumnRepeat65
      exact Finset.mem_filter.mpr ⟨positive,widthU,widthV,dV,α,β,majorU,majorV⟩
    · unfold directedNestedOneRepeat at h
      obtain ⟨positive,widthU,widthV,_,dV,α,β,majorU,majorV⟩ := Finset.mem_filter.mp h
      unfold directedOneColumnRepeat65
      exact Finset.mem_filter.mpr ⟨positive,widthU,widthV,dV,α,β,majorU,majorV⟩

theorem directedOneColumnRepeat65_card (q : C22ProjectiveRoot) :
    (directedOneColumnRepeat65 q).card=1331000 := by
  rw [directedOneColumnRepeat65_partition q,
    Finset.card_union_of_disjoint (oneColumnRepeat_branches_disjoint q),
    directedDisjointOneRepeat_card q,directedNestedOneRepeat_card_from_generated q]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
