module

public import Cyc22PaleyRowParent
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.SDiff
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

/-- All extensions of the encoded row by one new label. -/
@[expose] def addRow (r : RowParam) : Finset Shore :=
  ((rowCode r)ᶜ).image fun i => insert i (rowCode r)

theorem added_row {r : RowParam} {U : Shore}
    (hu : U.card = 8) (hs : rowCode r ⊆ U) :
    ∃ i ∉ rowCode r, U \ rowCode r = {i} ∧ insert i (rowCode r) = U := by
  have hc : (U \ rowCode r).card = 1 := by
    rw [Finset.card_sdiff_of_subset hs,hu,(row_stats r).1]
  obtain ⟨i,e⟩ := Finset.card_eq_one.mp hc
  have hi := Finset.mem_sdiff.mp (show i ∈ U \ rowCode r by
    rw [e]; exact Finset.mem_singleton_self _)
  refine ⟨i,hi.2,e,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · exact Finset.insert_subset hi.1 hs
  · rw [Finset.card_insert_of_notMem hi.2,hu,(row_stats r).1]

theorem mem_addRow {r : RowParam} {U : Shore} :
    U ∈ addRow r ↔ U.card = 8 ∧ rowCode r ⊆ U := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact ⟨by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi),(row_stats r).1],
      Finset.subset_insert _ _⟩
  · rintro ⟨hu,hs⟩
    obtain ⟨i,hi,_,e⟩ := added_row hu hs
    exact Finset.mem_image.mpr ⟨i,Finset.mem_compl.mpr hi,e⟩

theorem addRow_count (r : RowParam) : (addRow r).card = 15 := by
  have h : Set.InjOn (fun i => insert i (rowCode r)) (↑((rowCode r)ᶜ) : Set (Fin 22)) :=
    fun _ hi _ _ => (Finset.insert_inj (Finset.mem_compl.mp hi)).mp
  rw [addRow,Finset.card_image_of_injOn h,Finset.card_compl,Fintype.card_fin,(row_stats r).1]

theorem addRow_disjoint : (↑(Finset.univ : Finset RowParam) : Set RowParam).PairwiseDisjoint
    addRow := by
  intro r _ s _ hn
  apply Finset.disjoint_left.mpr
  intro U hr hs
  obtain ⟨hu,h⟩ := mem_addRow.mp hr
  exact hn (row_parent_unique hu h (mem_addRow.mp hs).2)

theorem up_rows_count : (Finset.univ.biUnion addRow).card = 660 := by
  rw [Finset.card_biUnion addRow_disjoint]
  simp only [addRow_count,Finset.sum_const,Finset.card_univ,RowParam,
    Fintype.card_prod,Fintype.card_bool,ZMod.card]; decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
