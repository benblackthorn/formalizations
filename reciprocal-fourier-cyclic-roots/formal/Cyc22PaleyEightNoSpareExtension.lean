module

public import Cyc22PaleyEightNoSpareLayer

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

variable {U V W : Shore} {q : C22ProjectiveRoot} {A B : Signal}

theorem edge_bounds (p : (U,V) ∈ positiveSites q 8 9) :
    min (majority U) (majority V) + min (bandMinority U) (bandMinority V) ≤ 7 ∧
    majority U + doubles V ≤ 7 ∧ doubles U + majority V ≤ 7 := by
  have e := (Finset.mem_filter.mp p).2
  have m : U.card ≤ V.card := by rw [(sizes p).1,(sizes p).2]; decide
  have r := positive_bounds m e.1 e.2
  rw [nine_rank p] at r
  exact r

theorem increase (h : V ⊆ W) (c : W.card = V.card + 1) :
    doubles W ≤ doubles V + 1 ∧ majority W ≤ majority V + 1 := by
  have e := lower h 0
  have o := lower h 1
  have h₁ := Finset.card_le_card e
  have h₂ := Finset.card_le_card o
  have h₃ := Finset.card_le_card (Finset.union_subset_union e o)
  have v := key_sizes V
  have w := key_sizes W
  have a := key_total V
  have b := key_total W
  rw [← key_majority,← key_majority]
  omega

theorem extend (p : (U,V) ∈ positiveSites q 8 9) (h : V ⊆ W)
    (c : W.card = V.card + 1) (e : On q U W A B) : (U,V) ∈ deleted := by
  obtain ⟨hu,hv⟩ := sizes p
  have hw : W.card = 10 := by omega
  obtain ⟨hd,hm⟩ := increase h c
  obtain ⟨_,he,ho⟩ := edge_bounds p
  have fit : Fits (U,W) := by
    change majority U + doubles W ≤ W.card ∧ doubles U + majority W ≤ W.card
    omega
  refine (deleted_iff q).mpr ⟨hv,W,h,?_⟩
  rw [positiveSites]
  exact Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hw⟩,fit,
    positive_of_channels (q := q) (U := U) (V := W) (A := A) (B := B) e⟩

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
