module

public import Cyc22DigitsLabelCentralFlatAdverse
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (Sides entry)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- T = omitted majority keys; Y = present minority keys. -/
@[expose] def pairedRow (b : Bool) (T Y : Keys) := place b Tᶜ Y

theorem paired_swap (b : Bool) (T Y : Keys) :
    (pairedRow b T Y)ᶜ = pairedRow (!b) Y T := by
  rw [pairedRow,pairedRow,place_flip,compl_compl]

theorem paired_data (b : Bool) {T Y : Keys} (ht : T.card = 2) (hy : Y.card = 2) :
    (pairedRow b T Y).card = 11 ∧ bandMinority (pairedRow b T Y) = 2 := by
  have hc : (Tᶜ).card = 9 := by rw [Finset.card_compl,ZMod.card,ht]
  obtain ⟨hu,hb,_⟩ := place_data b (show Y.card ≤ (Tᶜ).card by omega)
  rw [hy] at hu hb
  rw [hc] at hu
  exact ⟨hu,hb⟩

theorem paired_fit (b : Bool) (p : ColumnCode) {T Y : Keys}
    (ht : T.card = 2) (hy : Y.card = 2) : Fits (pairedRow b T Y,physicalColumn p) := by
  obtain ⟨hu,hb⟩ := paired_data b ht hy
  obtain ⟨hv,he,hr⟩ := physical_data p
  obtain ⟨ha,_,hu'⟩ := split_numbers (pairedRow b T Y)
  have hc := (split_numbers (physicalColumn p)).1
  change majority (pairedRow b T Y) + doubles (physicalColumn p) ≤ (physicalColumn p).card ∧
    doubles (pairedRow b T Y) + majority (physicalColumn p) ≤ (physicalColumn p).card
  omega

theorem zero_at_pair (q : C22ProjectiveRoot) (b : Bool) (p : ColumnCode)
    {T Y : Keys} (ht : T.card = 2) (hy : Y.card = 2) :
    (pairedRow b T Y,physicalColumn p) ∈ sectorMasks q 0 ↔
      (c22OrderedFourierMinor q (pairedRow b T Y) (physicalColumn p)).rank = 10 := by
  obtain ⟨hu,hb⟩ := paired_data b ht hy
  obtain ⟨hv,he,hr⟩ := physical_data p
  rw [sector_mem]
  refine ⟨fun h => h.1.2.2.2.2.2.2,fun h => ⟨⟨hu,hv,?_,?_,?_,?_,h⟩,?_⟩⟩
  · omega
  · omega
  · omega
  · omega
  · simp only [sector,ite_eq_left hb,ite_eq_left hr]

variable {s t y z : F}

theorem ordered_iff (q : C22ProjectiveRoot) (b : Bool) (p : ColumnCode)
    (hst : s ≠ t) (hyz : y ≠ z) :
    (pairedRow b {s,t} {y,z},physicalColumn p) ∈ sectorMasks q 0 ↔ same y z t s := by
  have ht := Finset.card_pair hst
  have hy := Finset.card_pair hyz
  have hu := (paired_data b ht hy).1
  have hv := (physical_data p).1
  let D := palette p.2.1 p.2.2
  rw [zero_at_pair q b p ht hy]
  exact gate_iff hu hv (paired_fit b p ht hy) (place_sides b ({s,t} : Keys)ᶜ {y,z})
    (place_sides p.1 Dᶜ D) (palette_sound p.2.1 p.2.2) hyz (compl_compl _)

/-- Explicit normalized null vector from the first omission s. -/
@[expose] def response (q : C22ProjectiveRoot) (h a y z s : F) :=
  twin q h y z (entry q a s z) (-entry q a s y)

theorem response_channels (q : C22ProjectiveRoot) (h : F) (d : Bool)
    (hyz : y ≠ z) (hs : same y z t s) :
    ChannelsAt q ({s,t} : Keys)ᶜ {y,z} (palette h d)ᶜ (palette h d)
      (synth q (target (tone d) h (response q h (tone d) y z s)))
      (synth q (response q h (tone d) y z s)) := by
  unfold response
  apply generate (palette_sound h d) hyz (fun e => entry_ne q (tone_ne d) s z e.1)
  intro x hx
  rw [compl_compl] at hx
  apply (entry_test q (tone_ne d) _ _ _ _).mpr
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact same_self _ _ _
  · exact hs

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
