module

public import ConductorDescent.Applications.FoldedFixed

/-!
# Orienting the common part

The signed supports and anchor stay in their original positions.
Reflect the complete frame if the common part has more sites in
the lower half than in the upper half.
-/

public section

namespace ConductorDescent.Folded

open Triples OddCatalog

open Progression (Coeffs)
open Unequal (Frame Test item)

variable {i : ℕ} {A X Z G : Part} {u v : Coeffs}

theorem oriented (h : Frame A X Z u v) (he : item i = (A, X \ Z, Z \ X))
    (hf : Unequal.fixed.testBit i = true) :
    ∃ G u' v', G ⊆ (A ∪ X \ Z ∪ Z \ X)ᶜ ∧ G.card = (X ∩ Z).card ∧
      (lower G).card ≤ (upper G).card ∧
      Test A (X \ Z ∪ G) (Z \ X ∪ G) u' v' (24 - X.card) := by
  have hs := Unequal.split X Z
  by_cases hl : (lower (X ∩ Z)).card ≤ (upper (X ∩ Z)).card
  · refine ⟨X ∩ Z, u, v, h.common, rfl, hl, ?_⟩
    rw [hs.1, hs.2]
    exact h.test
  obtain ⟨hz, hq⟩ := available he hf
  obtain ⟨_, ha, hp, hn⟩ := stable he hf
  have hg : (0 : ZMod 29) ∉ X ∩ Z := fun hx => hz (h.common hx)
  have hb := reverse_card hg
  have ht := length (flipSet (X ∩ Z))
  have hu := length (X ∩ Z)
  rw [flip_card] at ht
  have hr := h.pullback (show (-1 : ZMod 29) ≠ 0 by decide) 0
  refine ⟨flipSet (X ∩ Z), Unequal.reindex (-1) 0 u, Unequal.reindex (-1) 0 v,
    ?_, flip_card _, by omega, ?_⟩
  · rw [← hq]
    exact fun _ hi => flip_mem.mpr (h.common (flip_mem.mp hi))
  have hm (Y : Part) : flipSet (Y ∪ X ∩ Z) = flipSet Y ∪ flipSet (X ∩ Z) := by
    ext j
    simp only [flip_mem, Finset.mem_union]
  have hx := hm (X \ Z)
  have hy := hm (Z \ X)
  rw [hs.1, hp] at hx
  rw [hs.2, hn] at hy
  rw [← hx, ← hy, ← ha, ← flip_card X]
  exact hr.test

end ConductorDescent.Folded
