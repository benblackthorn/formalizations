module

public import Order25UnionDouble
public import Mathlib.SetTheory.Cardinal.Finite
import Order25LinesPhysicalCount
import Order25LinesFixedCount
import Mathlib.Data.Fintype.Card

/-! Derive the total and transpose-orbit counts from the component sizes. -/

public section

noncomputable section
namespace Order25.RowIncidence.Physical
open LegendrePairs.Order25.Lines.Orbit (Classes row_arm_count)
open LegendrePairs.Order25.Lines.Orbit.Compare (both_card fixed_card)
open scoped Classical

theorem total_lone : Nat.card Lone = 278505 := by
  have h := Fintype.card_subtype_compl Both
  have b := both_card
  rw [Nat.card_eq_fintype_card] at b
  rw [row_arm_count,b] at h
  rw [Nat.card_eq_fintype_card]
  exact h

theorem total_union : Nat.card OrdCode = 562546 := by
  have h := total_lone
  rw [Nat.card_eq_fintype_card] at h
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Classes ⊕ Lone) = 562546
  rw [Fintype.card_sum,row_arm_count,h]

theorem total_left : Nat.card FixedRows = 820 := fixed_card

theorem total_fixed : Nat.card Immobile = 820 :=
  (Nat.card_congr fixedEquiv.symm).trans total_left

theorem total_wide : Nat.card (Wide serial) = 281683 := by
  have h := doubled serial serial_injective
  have u := total_union
  have i := total_left
  rw [Nat.card_eq_fintype_card] at u i ⊢
  rw [u,i] at h
  omega

end Order25.RowIncidence.Physical
