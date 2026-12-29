module

public import Cyc22PaleyColumnParent
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Family obtained by deleting one label from the encoded column mask. -/
@[expose] def dropCol (v : ColParam) : Finset Shore :=
  (colCode v).image (colCode v).erase

theorem deleted_column {v : ColParam} {V : Shore}
    (hv : V.card = 9) (hs : V ⊆ colCode v) :
    ∃ i ∈ colCode v, colCode v \ V = {i} ∧ (colCode v).erase i = V := by
  have hc : (colCode v \ V).card = 1 := by
    rw [Finset.card_sdiff_of_subset hs,hv,(col_stats v).1]
  obtain ⟨i,e⟩ := Finset.card_eq_one.mp hc
  have hi := Finset.mem_sdiff.mp (show i ∈ colCode v \ V by
    rw [e]; exact Finset.mem_singleton_self _)
  refine ⟨i,hi.1,e,Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_)⟩
  · intro j hj
    exact Finset.mem_erase.mpr ⟨fun h => hi.2 (h ▸ hj),hs hj⟩
  · rw [Finset.card_erase_of_mem hi.1,hv,(col_stats v).1]

theorem mem_dropCol {v : ColParam} {V : Shore} :
    V ∈ dropCol v ↔ V.card = 9 ∧ V ⊆ colCode v := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨by rw [Finset.card_erase_of_mem hi,(col_stats v).1],Finset.erase_subset _ _⟩
  · rintro ⟨hv,hs⟩
    obtain ⟨i,hi,_,e⟩ := deleted_column hv hs
    exact Finset.mem_image.mpr ⟨i,hi,e⟩

theorem dropCol_count (v : ColParam) : (dropCol v).card = 10 := by
  rw [dropCol,Finset.card_image_of_injOn (Finset.erase_injOn _),(col_stats v).1]

theorem dropCol_disjoint : (↑(Finset.univ : Finset ColParam) : Set ColParam).PairwiseDisjoint
    dropCol := by
  intro v _ w _ hn
  apply Finset.disjoint_left.mpr
  intro V hv hw
  obtain ⟨h,hv'⟩ := mem_dropCol.mp hv
  exact hn (column_parent_unique h hv' (mem_dropCol.mp hw).2)

theorem down_cols_count : (Finset.univ.biUnion dropCol).card = 220 := by
  rw [Finset.card_biUnion dropCol_disjoint]
  simp only [dropCol_count,Finset.sum_const,Finset.card_univ,ColParam,
    Fintype.card_prod,Fintype.card_bool,ZMod.card]; decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
