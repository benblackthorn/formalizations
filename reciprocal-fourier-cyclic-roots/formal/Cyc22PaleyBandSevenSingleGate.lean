module

public import Cyc22PaleyBandSevenRemainder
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

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- A seven-site Paley restriction requires simultaneous membership of
the row family and inclusion in the signed column family. -/
abbrev CommonCode (U V : Shore) : Prop :=
  ∃ r v, rowCode r = U ∧ V ⊆ colCode v

theorem column_code (hp : (U,V) ∈ positiveSites q 7 7) (hm : majority U = 6) :
    (U,V) ∈ byColumn q ↔ CommonCode U V := by
  constructor
  · intro h
    obtain ⟨⟨X,W⟩,hg,hf⟩ := column_iff.mp h
    have hx : X = U := common_rows hg hf
    subst X
    obtain ⟨v,hv⟩ := signed_projection q U W hg hm
    obtain ⟨r,hr⟩ := lift_projected hg hm hv
    exact ⟨r,v,hr,(mem_faces.mp hf).2.2.trans hv⟩
  · rintro ⟨r,v,hr,hv⟩
    have hW : (U,colCode v) ∈ positiveSites q 7 10 := hr ▸ codes_positive q r v
    have h₁ : (colCode v).card = 10 := (mem_shape.mp (Finset.mem_filter.mp hW).1).2
    have h₂ : (U,colCode v) ∈ positiveSites q 7 (colCode v).card := by
      rw [h₁]
      exact hW
    have h₃ := Finset.card_le_card ((columns hp hv).mp h₂)
    exact Finset.mem_filter.mpr ⟨hp,by omega⟩

theorem six_orientation (hp : (U,V) ∈ positiveSites q 7 7) (hm : majority U = 6) :
    BandVisit (U,V) ∧ doubles V = 0 ∧ (majority V = 4 ∨ majority V = 5) := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp hp
  obtain ⟨hu,hv⟩ : U.card = 7 ∧ V.card = 7 := mem_shape.mp hs
  obtain ⟨h₁,h₂,h₃⟩ := positive_bounds (q := q) (U := U) (V := V) (by omega) hf hl
  simp only [loss_sites] at hl
  have hr : (c22OrderedFourierMinor q U V).rank < U.card := by omega
  obtain ⟨a,b,_⟩ := split_numbers U
  obtain ⟨d,e,_⟩ := split_numbers V
  change (doubles V < bandMinority U ∧ bandMinority U < bandMinority V) ∧ _
  omega

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
