module

public import ConductorDescent.Applications.PooledAdmissible
import ConductorDescent.Applications.SharedEndpoint
import ConductorDescent.Applications.TwoBlockProducts
import ConductorDescent.Applications.ThreeIncidences

/-!
# The original equations imply all three product tests

The phase map is injective on digits modulo twenty-five.
The size of a block is five times the slot multiplicity with
one subtracted at the mark.
-/

public section

namespace ConductorDescent.Pooled

variable {A B : CyclicTime 29 → ℂ} {ζ : ℂ} {u v : Word} {d i j k : Fin 25}

private theorem block_card (hζ : IsPrimitiveRoot ζ 25) (h : MarkedRow A 5 ζ u) (d : Fin 25) :
    (blockBin A 5 (SharpData.phase ζ d)).card = (digitProducts u d).card := by
  rw [h.products hζ]
  exact Finset.card_image_of_injective _
    (Function.Injective.prodMap (SharpData.phase_injective hζ) (SharpData.phase_injective hζ))

private theorem read_outer (p : Presentation A B ζ u v) (hd : d ≠ 0)
    (ha : digitProducts u d = {(i, j), (j, k)}) (hb : digitProducts v d = ∅) :
    (i.val = 0 ↔ k.val = 0) ∧ number u i.val = number u k.val := by
  let f := SharpData.phase ζ
  have h₁ : blockBin A 5 (f d) = {(f i, f j), (f j, f k)} := by
    rw [p.left.products p.root, ha, Finset.image_insert, Finset.image_singleton]
  have h₂ : blockBin B 5 (f d) = ∅ := by
    rw [p.right.products p.root, hb, Finset.image_empty]
  obtain ⟨hc, hm, _⟩ := shared_endpoint (a := 2) p.normalized (by decide)
    (SharpData.phase_nonzero p.root hd) h₁ h₂
  have one (l : Fin 25) : f l = 1 ↔ l = 0 := by
    rw [← SharpData.phase_zero ζ, (SharpData.phase_injective p.root).eq_iff]
  rw [one, one] at hm
  rw [p.left.card p.root, p.left.card p.root, blockCard, blockCard,
    ← number_val, ← number_val] at hc
  have hn (l : Fin 25) : l.val = 0 ↔ l = 0 := by rw [Fin.ext_iff]; rfl
  rw [hn, hn]
  refine ⟨hm, ?_⟩
  split_ifs at hc <;> omega

theorem Presentation.admissible (p : Presentation A B ζ u v) : Admissible u v := by
  refine ⟨fun d hd => ?_, fun d hd => ?_, fun r hr d hd i j k he => ?_⟩
  · have h := two_block_products p.split (show 5 ∣ 5 by decide)
      (SharpData.phase_nonzero p.root hd)
    dsimp only at h
    rw [block_card p.root p.left, block_card p.root p.right] at h
    rw [merged_card]
    exact h
  · obtain ⟨s, hs⟩ := p.left
    obtain ⟨t, ht⟩ := p.right
    rw [← slot_bin p.root hs, ← slot_bin p.root ht]
    exact three_incidences p.split (by decide) s t (SharpData.phase_nonzero p.root hd)
  obtain ⟨ha, hb⟩ := edge_form hr he
  exact read_outer (p.select hr) hd ha hb

end ConductorDescent.Pooled
