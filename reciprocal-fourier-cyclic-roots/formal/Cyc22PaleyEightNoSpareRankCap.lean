module

public import Cyc22PaleyEightNoSpareFullLine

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

variable {q : C22ProjectiveRoot} {U V W : Shore} {A B : Signal}

theorem more_keys (h : V ⊆ W) :
    doubles W + V.card ≤ doubles V + W.card ∧
    majority W + V.card ≤ majority V + W.card := by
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

theorem extension_edges (p : (U,V) ∈ positiveSites q 8 9)
    (h : V ⊆ W) (w : On q U W A B) :
    min (majority U) (majority W) + min (bandMinority U) (bandMinority W) ≤ 7 ∧
    majority U + doubles W ≤ 7 ∧ doubles U + majority W ≤ 7 := by
  obtain ⟨hu,hv⟩ := sizes p
  obtain ⟨hd,hm⟩ := more_keys h
  obtain ⟨_,ha,hb⟩ := edge_bounds p
  have fit : Fits (U,W) := by
    change majority U + doubles W ≤ W.card ∧ doubles U + majority W ≤ W.card
    omega
  have u := Finset.card_le_card h
  have v := positive_of_channels (q := q) (U := U) (V := W) (A := A) (B := B) w
  have j := positive_bounds (by omega : U.card ≤ W.card) fit v
  simp only [loss_sites] at v
  change (0:ℤ) < (U.card : ℤ) - ((c22OrderedFourierMinor q U W).rank : ℤ) at v
  omega

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
