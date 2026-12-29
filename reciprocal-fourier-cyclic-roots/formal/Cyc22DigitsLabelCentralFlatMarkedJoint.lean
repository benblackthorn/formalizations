module

public import Cyc22DigitsLabelCentralFlatMarkedBin
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Same q, simultaneous literal complements, no chart hypothesis. -/
theorem eleven_compl (q : C22ProjectiveRoot) {U V : Shore}
    (hu : U.card = 11) (hv : V.card = 11) :
    (c22OrderedFourierMinor q Uᶜ Vᶜ).rank = (c22OrderedFourierMinor q U V).rank := by
  have h := loss_cross q (V,U)
  rw [loss_sites,loss_sites] at h
  change ((Uᶜ).card : ℤ) - ((c22OrderedFourierMinor q Uᶜ Vᶜ).rank : ℤ) =
    (V.card : ℤ) - ((c22OrderedFourierMinor q V U).rank : ℤ) at h
  rw [← c22OrderedFourierMinor_rank_swap q V U] at h
  have hc := shore_size U
  omega

theorem live_sector {q : C22ProjectiveRoot} {p : Masks} {i : Fin 8}
    (h : p ∈ sectorMasks q i) : Live q p ↔ lineBin q p = (0,0) := by
  rw [sectorMasks,Finset.mem_filter] at h
  obtain ⟨ht,hl⟩ := line_mem.mp (front_mem.mp h.1).1
  exact ⟨fun e => e.2.2,fun e => ⟨ht,hl,e⟩⟩

variable {q : C22ProjectiveRoot} {N : Keys} {u v y z s t : F}

/-- Under simultaneous complement, the new omissions are the
old minority sites and the new double is the old hole. -/
theorem complementary_offer (m : InBand u v N) (hst : s ≠ t) (hyz : y ≠ z)
    (he : request q N u v y z s = request q N u v y z t) :
    request q N v u s t y = request q N v u s t z := by
  have ht := Finset.card_pair hst
  have hy := Finset.card_pair hyz
  have h := eleven_compl q (paired_data true ht hy).1 (marked_data true m).1
  rw [paired_swap,markedColumn,marked_flip] at h
  apply (marked_iff q (!true) (!true) (reverse_band m) hyz hst).mp
  apply (marked_gate q (!true) (!true) (reverse_band m) hy ht).mpr
  exact h.trans (marked_rank_bin true true m hst hyz he).1

theorem marked_joint (b c : Bool) (m : InBand u v N) (hst : s ≠ t) (hyz : y ≠ z)
    (he : request q N u v y z s = request q N u v y z t) :
    Joint q (pairedRow b {s,t} {y,z},markedColumn c u v N) ↔
      markedBin q N u v y z s = (0,0) ∧ markedBin q N v u s t y = (0,0) := by
  have eh := complementary_offer m hst hyz he
  have hm := (marked_iff q b c m hst hyz).mpr he
  have hn := (marked_iff q (!b) (!c) (reverse_band m) hyz hst).mpr eh
  have ho :
      other (pairedRow b {s,t} {y,z},markedColumn c u v N) =
        (pairedRow (!b) {y,z} {s,t},markedColumn (!c) v u N) := by
    change ((pairedRow b {s,t} {y,z})ᶜ,(place c (bright v N) (dark u N))ᶜ) = _
    rw [paired_swap,marked_flip]
  rw [Joint,ho,live_sector hm,live_sector hn,marked_read q b c m hst hyz he,
    marked_read q (!b) (!c) (reverse_band m) hyz hst eh]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
