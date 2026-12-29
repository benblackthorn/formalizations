module

public import Cyc22TwelveSite
public import Cyc22SquareKeys
import Mathlib.Data.Finset.Card

/-! There is exactly one missing residue, and each other residue has its actual parity. -/

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
namespace SingleSeven

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- Missing column residue with disjoint parity sets covering the other residues. -/
structure Hole (V : Shore) where
  /-- Column residue absent from both parity sets. -/
  z : K
  apart : Disjoint (keys V 0) (keys V 1)
  seen : ∀ y : K, y ∈ keys V 0 ∪ keys V 1 ↔ y ≠ z

theorem one_hole {V : Shore} (hc : V.card = 10) (hd : doubles V = 0) :
    Nonempty (Hole V) := by
  have hs := key_sizes V
  rw [hd, add_zero, hc] at hs
  have ha : Disjoint (keys V 0) (keys V 1) :=
    Finset.card_union_eq_card_add_card.mp (hs.trans (hc.symm.trans (key_total V).symm))
  have h1 : ((keys V 0 ∪ keys V 1 : Finset K)ᶜ).card = 1 := by
    rw [Finset.card_compl, hs, show Fintype.card K = 11 from ZMod.card 11]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp h1
  refine ⟨⟨z,ha,fun y => ?_⟩⟩
  have he : y ∉ keys V 0 ∪ keys V 1 ↔ y = z := by
    rw [← Finset.mem_compl, hz, Finset.mem_singleton]
  constructor
  · exact fun hy h => he.mpr h hy
  · intro hy
    by_contra hn
    exact hy (he.mp hn)

variable {V : Shore}

theorem seen_in_hole (c : Hole V) (j : ↥V) : residue j.val ≠ c.z := by
  apply (c.seen _).mp
  have h := key_read j
  generalize parity j.val = e at h
  fin_cases e
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ h

theorem column_of_key (c : Hole V) {y : K} (hy : y ≠ c.z) :
    ∃ j : ↥V, residue j.val = y := by
  rcases Finset.mem_union.mp ((c.seen y).mpr hy) with h|h
  · exact ⟨⟨site 0 y, mem_keys.mp h⟩, residue_site 0 y⟩
  · exact ⟨⟨site 1 y, mem_keys.mp h⟩, residue_site 1 y⟩

end SingleSeven
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
end
