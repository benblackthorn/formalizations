module

public import Cyc22PaleyLastColumn
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {C D X Y : Keys} {A B : Signal} {y : F}

/-- The two row layers have sizes six and one in either order. -/
abbrev RowSixOne (X Y : Keys) : Prop :=
  (X.card = 6 ∧ Y.card = 1) ∨ (X.card = 1 ∧ Y.card = 6)

/-- Neither parity choice is canonicalized or charged twice. -/
theorem complete_signs (b : TwoKeys C D ∨ TwoKeys D C) (hx : X.card = 6)
    (v : ChannelsAt q X {y} C D A B) :
    ∃ E L z, C ⊆ E ∧ D ⊆ L ∧ OneHole E L z ∧ ChannelsAt q X {y} E L A B := by
  rcases b with a|a
  · obtain ⟨l,z,ho,ht⟩ := restore_negative a hx v
    exact ⟨C,insert l D,z,Finset.Subset.refl _,Finset.subset_insert _ _,ho,ht⟩
  · obtain ⟨l,z,ho,ht⟩ := restore_negative a hx v.exchange
    refine ⟨insert l C,D,z,Finset.subset_insert _ _,Finset.Subset.refl _,ho.exchange,?_⟩
    simpa only [neg_neg] using ht.exchange

/-- The very same A,B work on the enlarged columns. -/
theorem complete_rows (b : TwoKeys C D ∨ TwoKeys D C) (h : RowSixOne X Y)
    (v : ChannelsAt q X Y C D A B) :
    ∃ E L z, C ⊆ E ∧ D ⊆ L ∧ OneHole E L z ∧ ChannelsAt q X Y E L A B := by
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
  · obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp hy
    exact complete_signs b hx v
  · obtain ⟨y,rfl⟩ := Finset.card_eq_one.mp hx
    obtain ⟨E,L,z,he,hl,ho,ht⟩ := complete_signs b hy v.swap
    exact ⟨E,L,z,he,hl,ho,ht.swap⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
