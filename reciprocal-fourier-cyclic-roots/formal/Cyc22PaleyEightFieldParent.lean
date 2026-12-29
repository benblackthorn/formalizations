module

public import Cyc22PaleyEightTotal
public import Cyc22PaleyColumnFibre
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace EightField

/-- Parent row masks obtained by adjoining sites or taking the opposite full cell. -/
@[expose] def parentRows : Finset Shore :=
  Finset.univ.biUnion addRow ∪ fullCell oppositeU

theorem parent_distinct : Disjoint (Finset.univ.biUnion addRow) (fullCell oppositeU) := by
  apply Finset.disjoint_left.mpr
  intro U hu hv
  obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp hu
  exact no_cell_parent hv r (mem_addRow.mp hr).2

theorem parent_rows_count : parentRows.card = 770 := by
  rw [parentRows,Finset.card_union_of_disjoint parent_distinct,
    up_rows_count,opposite_cell_size]

theorem parent_iff (q : C22ProjectiveRoot) {U W : Shore} :
    (U,W) ∈ positiveSites q 8 10 ↔ U ∈ parentRows ∧ ∃ v, colCode v = W := by
  rw [eight_sites,firstEight,rowShadow,oppositeCell,show tenV = colCode (0,false) by decide,
    col_cell,parentRows]
  simp only [Finset.mem_union,Finset.mem_product,mem_shadowProduct,Finset.mem_image]
  constructor
  · rintro (⟨h,v,_,e⟩|⟨h,v,_,e⟩)
    · exact ⟨.inl h,v,e⟩
    · exact ⟨.inr h,v,e⟩
  · rintro ⟨h,v,e⟩
    rcases h with h | h
    · exact .inl ⟨h,v,Finset.mem_univ _,e⟩
    · exact .inr ⟨h,v,Finset.mem_univ _,e⟩

/-- Shadow product of the parent rows and the column deletions. -/
@[expose] def deleted : Finset Masks :=
  shadowProduct parentRows (Finset.univ.biUnion dropCol)

theorem deleted_count : deleted.card = 169400 := by
  exact card_shadowProduct parent_rows_count down_cols_count

theorem deleted_iff (q : C22ProjectiveRoot) {U V : Shore} :
    (U,V) ∈ deleted ↔ V.card = 9 ∧ ∃ W, V ⊆ W ∧ (U,W) ∈ positiveSites q 8 10 := by
  rw [deleted,mem_shadowProduct,Finset.mem_biUnion]
  constructor
  · rintro ⟨h,v,_,hv⟩
    obtain ⟨hc,hs⟩ := mem_dropCol.mp hv
    exact ⟨hc,colCode v,hs,(parent_iff q).mpr ⟨h,v,rfl⟩⟩
  · rintro ⟨hc,W,hs,hp⟩
    obtain ⟨h,v,rfl⟩ := (parent_iff q).mp hp
    exact ⟨h,v,Finset.mem_univ _,mem_dropCol.mpr ⟨hc,hs⟩⟩

end EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
