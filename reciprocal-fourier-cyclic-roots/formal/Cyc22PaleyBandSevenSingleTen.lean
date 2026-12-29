module

public import Cyc22PaleyBandSevenSingleGate
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

variable {q : C22ProjectiveRoot} {U V W : Shore} {T p : Masks}

/-- Full ten-column contact forces majority six on the *same* U. -/
theorem ten_majority (hp : (U,W) ∈ positiveSites q 7 10) : majority U = 6 := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ : U.card = 7 ∧ W.card = 10 := mem_shape.mp hs
  obtain ⟨ha,hb,_⟩ := split_numbers U
  obtain ⟨hc,hd,_⟩ := split_numbers W
  obtain ⟨ht,h₁,h₂⟩ := positive_bounds (U := U) (V := W) (q := q) (by omega) hf hl
  simp only [loss_sites] at hl
  omega

theorem ten_iff (ht : (U,V) ∈ positiveSites q 7 7) :
    (base q (U,V)).2.card = 10 ↔ (U,V) ∈ byColumn q ∧ majority U = 6 := by
  constructor
  · intro hc
    have hf := (columns ht (base_below q (U,V)).2).mpr (Finset.Subset.refl _)
    rw [hc] at hf
    exact ⟨Finset.mem_filter.mpr ⟨ht,by omega⟩,ten_majority hf⟩
  · rintro ⟨hv,hm⟩
    obtain ⟨r,v,hr,hv'⟩ := (column_code ht hm).mp hv
    have hw : (U,colCode v) ∈ positiveSites q 7 10 := hr ▸ codes_positive q r v
    have h₁ : (colCode v).card = 10 := (mem_shape.mp (Finset.mem_filter.mp hw).1).2
    have h₂ : (U,colCode v) ∈ positiveSites q 7 (colCode v).card := by rw [h₁]; exact hw
    have hg := Finset.card_le_card ((columns ht hv').mp h₂)
    have hs := possibilities ht
    omega

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
