module

public import Cyc22PaleyEightNoSparePhysical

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

variable {q : C22ProjectiveRoot} {L U V W : Shore} {A B : Signal}

theorem row_sub (h : L ⊆ U) :
    majority L ≤ majority U ∧ doubles L ≤ doubles U := by
  have a := lower h 0
  have b := lower h 1
  constructor
  · rw [← key_majority,← key_majority]
    exact max_le_max (Finset.card_le_card a) (Finset.card_le_card b)
  rw [← key_inter,← key_inter]
  apply Finset.card_le_card
  intro x hx
  obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hx
  exact Finset.mem_inter.mpr ⟨a ha,b hb⟩

/-- The signed column set is unchanged. The reduced row set fits by
two genuine subset inequalities, not by an implied rank test. -/
theorem seven_child (p : (U,V) ∈ positiveSites q 8 9)
    (h : L ⊆ U) (hc : L.card = 7) (w : On q L V A B) :
    (L,V) ∈ positiveSites q 7 9 := by
  obtain ⟨hm,hd⟩ := row_sub h
  have hf := (Finset.mem_filter.mp p).2.1
  change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card at hf
  have fit : Fits (L,V) := by
    change majority L + doubles V ≤ V.card ∧ doubles L + majority V ≤ V.card
    omega
  rw [positiveSites]
  exact Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hc,(sizes p).2⟩,fit,
    positive_of_channels (q := q) (U := L) (V := V) (A := A) (B := B) w⟩

theorem child_sizes (p : (L,V) ∈ positiveSites q 7 9) :
    majority L = 6 ∧ majority V = 5 ∧ doubles V = 0 := by
  obtain ⟨a,b⟩ := mem_shape.mp (Finset.mem_filter.mp p).1
  change L.card = 7 at a
  change V.card = 9 at b
  obtain ⟨f,v⟩ := (Finset.mem_filter.mp p).2
  change Fits (L,V) at f
  change 0 < loss q (sites (L,V)) at v
  have h := positive_bounds (by omega : L.card ≤ V.card) f v
  simp only [loss_sites] at v
  change (0:ℤ) < (L.card : ℤ) - ((c22OrderedFourierMinor q L V).rank : ℤ) at v
  have u := split_numbers L
  have r := split_numbers V
  omega

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
