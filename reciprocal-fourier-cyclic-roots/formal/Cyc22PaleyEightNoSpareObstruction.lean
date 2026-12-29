module

import Cyc22PaleyEightNoSpareDisjoint
public import Cyc22PaleyEightNoSpareTransfer

import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FiveCut

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}

/-- A candidate on three minority rows must simultaneously satisfy
the same normalized determinant at *two distinct* linear offsets. -/
structure Test (Y : Keys) (m : CentralFold.TripleJets.Labels) (t : Quartet) (h j : F) : Prop where
  three : Y.card = 3
  separate : Clean m
  away : ∀ x ∈ Y, x ∉ Sites m
  distinct : h ≠ j
  first : ∀ n, n ≤ 3 → (∑ x ∈ Y, (polyAt t m h x).coeff n) = 0
  second : ∀ n, n ≤ 3 → (∑ x ∈ Y, (polyAt t m j x).coeff n) = 0

theorem test_of_channels (w : ChannelsAt q X Y C D A B) (hy : Y.card = 3)
    (e : Disjoint X Y) (r : (X ∪ Y).card = 8) (c : C.card = 7) (d : D.card = 2) :
    ∃ m t h j, Test Y m t h j := by
  have u := (full_seven w e r c).1
  have hr : ((X ∪ Y)ᶜ).card = 3 := by rw [Finset.card_compl,ZMod.card,r]
  have hc : (Cᶜ).card = 4 := by rw [Finset.card_compl,ZMod.card,c]
  obtain ⟨m,hm,im⟩ := pack_three hr
  obtain ⟨t,ht,it⟩ := quartet hc
  obtain ⟨i,k,ik,v⟩ := Finset.card_eq_two.mp d
  have hi : i ∈ D := by rw [v]; simp
  have hk : k ∈ D := by rw [v]; simp
  have a := border_zero w e c it im (Finset.mem_inter.mpr ⟨u hi,hi⟩)
  have b := border_zero w e c it im (Finset.mem_inter.mpr ⟨u hk,hk⟩)
  refine ⟨m,t,argument t i,argument t k,hy,hm,?_,?_,?_,?_⟩
  · intro x hx
    rw [im]
    exact fun l => Finset.mem_compl.mp l (Finset.mem_union_right _ hx)
  · exact fun z => ik (add_right_cancel z)
  · exact fun n hn => vanish_poly a ht (by omega)
  exact fun n hn => vanish_poly b ht (by omega)

end FiveCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
