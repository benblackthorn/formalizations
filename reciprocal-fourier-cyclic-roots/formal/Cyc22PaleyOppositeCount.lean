module

public import Cyc22PaleyOppositeCell
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- Union of the row extensions and the opposite configuration. -/
@[expose] def firstEight : Finset Masks := rowShadow ∪ oppositeCell

theorem firstEight_size : firstEight.card = 16940 := by
  rw [firstEight,Finset.card_union_of_disjoint separate_from_shadow,
    row_shadow_count,opposite_count]

theorem firstEight_sub (q : C22ProjectiveRoot) : firstEight ⊆ positiveSites q 8 10 :=
  Finset.union_subset (row_shadow_sub q) (opposite_sub q)

theorem firstEight_loss (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ firstEight) :
    Fits p ∧ loss q (sites p) = 1 := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp (firstEight_sub q hp)
  have hu := simple_cap q (by decide : SimpleShape 8 10) hs hf
  exact ⟨hf,by omega⟩

/-- The independent upper obligation. This file does not assume
that an old total is the cardinality of this positive set. -/
abbrev EightExhaust (q : C22ProjectiveRoot) : Prop :=
  ∀ U V : Shore, (U,V) ∈ positiveSites q 8 10 →
    (∀ W ⊆ U, (W,V) ∉ positiveSites q 7 10) → (U,V) ∈ oppositeCell

theorem eight_from_exhaust {q : C22ProjectiveRoot} (h : EightExhaust q) :
    positiveSites q 8 10 = firstEight := by
  apply Finset.Subset.antisymm _ (firstEight_sub q)
  rintro ⟨U,V⟩ hp
  have hu : U.card = 8 := (mem_shape.mp (Finset.mem_filter.mp hp).1).1
  by_cases he : ∃ W ⊆ U, (W,V) ∈ positiveSites q 7 10
  · exact Finset.mem_union.mpr (.inl ((mem_rowShadow q).mpr ⟨hu,he⟩))
  · exact Finset.mem_union.mpr (.inr (h U V hp (fun W hw e => he ⟨W,hw,e⟩)))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
