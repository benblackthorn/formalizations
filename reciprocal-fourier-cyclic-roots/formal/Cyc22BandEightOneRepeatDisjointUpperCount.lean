module

public import Cyc22BandEightOneRepeatMountRestore

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open AdjFold.Twelve (opp)

/-- Ordered original (6,5) positive squares at width eight, with
disjoint row layers and exactly one repeated column key. -/
@[expose] noncomputable def directedDisjointOneRepeat (q : C22ProjectiveRoot) :
    Finset (Shore × Shore) := by
  classical
  exact (positiveSites q 8 8).filter fun P =>
    P.1.card = 8 ∧ P.2.card = 8 ∧ doubles P.1 = 0 ∧ doubles P.2 = 1 ∧
      ∃ α β : Fin 2, (keys P.1 α).card = 6 ∧ (keys P.2 β).card = 5

theorem oriented_keys_overlap (U : Shore) (α : Fin 2) :
    (keys U α ∩ keys U (opp α)).card = doubles U := by
  rcases bits α with rfl | rfl
  · rw [show opp (0 : Fin 2) = 1 by decide,key_inter]
  · rw [show opp (1 : Fin 2) = 0 by decide,Finset.inter_comm,key_inter]

theorem directedDisjointOneRepeat_subset_mount (q : C22ProjectiveRoot) :
    directedDisjointOneRepeat q ⊆ (normalizedOneRepeatAccepted.product
      (Finset.univ : Finset OneRepeatMountParameters)).image mountOneRepeatChart := by
  classical
  rintro ⟨U,V⟩ hUV
  unfold directedDisjointOneRepeat at hUV
  obtain ⟨pos,hU,hV,dU,dV,α,β,mU,mV⟩ := Finset.mem_filter.mp hUV
  have disj : Disjoint (keys U α) (keys U (opp α)) := by
    rw [Finset.disjoint_iff_inter_eq_empty,← Finset.card_eq_zero,oriented_keys_overlap,dU]
  have k : (keys V β ∩ keys V (opp β)).card = 1 := by
    rw [oriented_keys_overlap,dV]
  obtain ⟨h,hh⟩ := Finset.card_eq_one.mp k
  exact (nativeLabels U V α β hU hV mU mV h hh).in_mounted_chart_image q pos hh mU disj

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
