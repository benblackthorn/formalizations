module

public import Cyc22DigitsLabelCentralFlatJetQuiet
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {T Y : Keys} {q : C22ProjectiveRoot} {d : Bool} {h : F}
  {y : Labels} {z : Vec ℂ} {V : Shore}

theorem three_data (b : Bool) (ht : T.card = 3) (hy : Y.card = 3) :
    (pairedRow b T Y).card = 11 ∧ bandMinority (pairedRow b T Y) = 3 := by
  have hc : (Tᶜ).card = 8 := by rw [Finset.card_compl,ZMod.card,ht]
  obtain ⟨hu,hb,_⟩ := place_data b (show Y.card ≤ (Tᶜ).card by omega)
  rw [hy] at hu hb
  rw [hc] at hu
  exact ⟨hu,hb⟩

/-- Eleven column sites with minority four or five and at most one doubled key. -/
abbrev ValidColumn (V : Shore) :=
  V.card = 11 ∧ 4 ≤ bandMinority V ∧ bandMinority V ≤ 5 ∧ doubles V < 2

theorem valid_full (p : ColumnCode) : ValidColumn (physicalColumn p) := by
  obtain ⟨hv,hm,hr⟩ := physical_data p
  exact ⟨hv,by omega,by omega,by omega⟩

theorem valid_marked (c : Bool) {u v : F} {N : Keys}
    (m : InBand u v N) (hl : 3 ≤ N.card) : ValidColumn (markedColumn c u v N) := by
  obtain ⟨hv,hm,hr⟩ := marked_data c m
  have hu := m.upper
  exact ⟨hv,by omega,by omega,by omega⟩

theorem three_fit (b : Bool) (ht : T.card = 3) (hy : Y.card = 3) (hv : ValidColumn V) :
    Fits (pairedRow b T Y,V) := by
  obtain ⟨hu,hb⟩ := three_data b ht hy
  obtain ⟨hv,he,hk,hr⟩ := hv
  obtain ⟨ha,_,hu'⟩ := split_numbers (pairedRow b T Y)
  have hc := (split_numbers V).1
  change majority (pairedRow b T Y) + doubles V ≤ V.card ∧
    doubles (pairedRow b T Y) + majority V ≤ V.card
  omega

theorem three_gate (b : Bool) (ht : T.card = 3) (hy : Y.card = 3) (hv : ValidColumn V) :
    (pairedRow b T Y,V) ∈ sectorMasks q 2 ↔
      (c22OrderedFourierMinor q (pairedRow b T Y) V).rank = 10 := by
  obtain ⟨hu,hb⟩ := three_data b ht hy
  obtain ⟨hv,he,hk,hr⟩ := hv
  rw [sector_mem]
  refine ⟨fun p => p.1.2.2.2.2.2.2,fun p => ⟨⟨hu,hv,by omega,by omega,hk,by omega,p⟩,?_⟩⟩
  simp only [sector,hb,ite_eq_right (by decide : (3 : ℕ) ≠ 2),ite_true,ite_eq_left hr]

theorem plain_gate (q : C22ProjectiveRoot) (b c : Bool) (h : F) (d : Bool)
    (ht : T.card = 3) (hy : Clean y) :
    (pairedRow b T (Sites y),physicalColumn (c,h,d)) ∈ sectorMasks q 2 ↔
      ∃ z, Quiet q d y T z := by
  have h₃ := three_keys hy
  have hv := valid_full (c,h,d)
  rw [three_gate b ht h₃ hv]
  rw [channels_iff (three_data b ht h₃).1 hv.1 (three_fit b ht h₃ hv)
    (place_sides b Tᶜ (Sites y)) (place_sides c (palette h d)ᶜ (palette h d))]
  exact ⟨fun ⟨_,_,w⟩ => ⟨_,from_full ht hy w⟩,fun ⟨_,p⟩ => ⟨_,_,to_full h hy p⟩⟩

theorem ordered_triple (b c : Bool) (h : F) (ht : T.card = 3) (hy : Clean y)
    (p : Quiet q d y T z) :
    (c22OrderedFourierMinor q (pairedRow b T (Sites y)) (physicalColumn (c,h,d))).rank = 10 ∧
    loss q (sites (pairedRow b T (Sites y),physicalColumn (c,h,d))) = 1 ∧
    lineBin q (pairedRow b T (Sites y),physicalColumn (c,h,d)) =
      channelBin q (plainA q h d y z) (plainB q h y z) := by
  have h₃ := three_keys hy
  have hv := valid_full (c,h,d)
  exact rank_bin (three_data b ht h₃).1 hv.1 (three_fit b ht h₃ hv)
    (place_sides b Tᶜ (Sites y)) (place_sides c (palette h d)ᶜ (palette h d)) (to_full h hy p)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
