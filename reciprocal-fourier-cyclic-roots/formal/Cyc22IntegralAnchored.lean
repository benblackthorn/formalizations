module

public import Cyc22IntegralHoles

/-! Choose a nonzero minority residue; orientation changes are confined to the two legal spins. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold.EvenCenter

/-- Three occupied odd-slice residues including at least one unit endpoint. -/
@[expose] def Anchored (W : Shore) : Prop :=
  (occupied (slice W 1)).card = 3 ∧
    ((1 : F) ∈ occupied (slice W 1) ∨ (-1 : F) ∈ occupied (slice W 1))

theorem anchor_row {W : Shore} (hc : W.card = 9) (hm : majority W = 6) :
    ∃ s : Spin, Anchored (turn s W) := by
  have ht := slice_total W
  have he := (slice_majority W).trans hm
  have hs : ∃ b : ZMod 2, (slice W b).card = 3 := by
    by_cases h : (slice W 0).card = 3
    · exact ⟨0, h⟩
    · exact ⟨1, by omega⟩
  obtain ⟨b, hb⟩ := hs
  have hsize := (slice_occupied W b).trans hb
  have hne : ∃ x ∈ occupied (slice W b), x ≠ 0 := by
    by_contra h
    have hsub : occupied (slice W b) ⊆ ({0} : Keys) := by
      intro x hx
      apply Finset.mem_singleton.mpr
      by_contra heq
      exact h ⟨x, hx, heq⟩
    have heq := Finset.card_le_card hsub
    rw [Finset.card_singleton, hsize] at heq
    omega
  obtain ⟨x, hx, hn⟩ := hne
  obtain ⟨a, ha⟩ := scale_unit hn
  let s : Spin := (a, 1 - b)
  have heq : b + s.2 = 1 := by
    change b + (1 - b) = (1 : ZMod 2)
    rw [add_comm, sub_add_cancel]
  have e := turn_slice s W b
  rw [heq] at e
  refine ⟨s, ?_, ?_⟩
  · rw [slice_occupied, e, turn_card, hb]
  · rw [e, turn_occupied]
    rcases ha with ha | ha
    · exact Or.inl (Finset.mem_image.mpr ⟨x, hx, ha⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨x, hx, ha⟩)

theorem positioned (q : C22ProjectiveRoot) {p : Masks} (hp : p ∈ centered q) :
    ∃ (g : Spins) (z : F), act g p ∈ centered q ∧
      Anchored (act g p).1 ∧ Holes (act g p).2 z := by
  obtain ⟨a, z, h⟩ := centered_holes q hp
  have he := hp
  rw [centered, Finset.mem_filter, mem_oneSites, mem_shape] at he
  obtain ⟨s, hs⟩ := anchor_row he.1.1.1 he.1.2.2.2.1
  exact ⟨(s, (a, 0)), z, act_centered q _ hp, hs, h⟩

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
