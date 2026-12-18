module

public import ConductorDescent.Applications.UnequalAffine

/-!
# The two halves of the available sites

Orient a set by reflection so that at most half its sites are
among the first fourteen nonzero residues. Reflection interchanges
the halves whenever the set avoids zero.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

/-- Reflection about zero. -/
@[expose]
def flipSet (G : Part) := pull (-1) 0 G

/-- Sites in the first half, including zero if present. -/
@[expose]
def lower (G : Part) := G.filter fun i => i.val < 15

/-- Sites in the second half. -/
@[expose]
def upper (G : Part) := G.filter fun i => ¬i.val < 15

variable {G H : Part}

theorem flip_mem {i : ZMod 29} : i ∈ flipSet G ↔ -i ∈ G := by
  simp [flipSet, pull_mem]

theorem flip_card (G : Part) : (flipSet G).card = G.card :=
  pull_card (by decide) 0 G

theorem halves (G : Part) : lower G ∪ upper G = G := by
  ext i
  simp only [lower, upper, Finset.mem_union, Finset.mem_filter]
  tauto

theorem length (G : Part) : (lower G).card + (upper G).card = G.card :=
  Finset.card_filter_add_card_filter_not (fun i : ZMod 29 => i.val < 15)

theorem reverse_card (hz : (0 : ZMod 29) ∉ G) :
    (lower (flipSet G)).card = (upper G).card := by
  suffices lower (flipSet G) = flipSet (upper G) by rw [this, flip_card]
  ext i
  simp only [lower, upper, Finset.mem_filter, flip_mem]
  refine and_congr_right fun hi => ?_
  have hn : i ≠ 0 := fun h => hz (by simpa [h] using hi)
  exact (by decide : ∀ j : ZMod 29, j ≠ 0 → (j.val < 15 ↔ ¬(-j).val < 15)) i hn

theorem equal_sides (hz : (0 : ZMod 29) ∉ G) (he : flipSet G = G) {n : ℕ}
    (hc : G.card = 2 * n) : (lower G).card = n ∧ (upper G).card = n := by
  have hh := length G
  have h := reverse_card hz
  rw [he] at h
  omega

theorem low_sub (h : G ⊆ H) : lower G ⊆ lower H :=
  Finset.filter_subset_filter _ h

theorem high_sub (h : G ⊆ H) : upper G ⊆ upper H :=
  Finset.filter_subset_filter _ h

end ConductorDescent.Folded
