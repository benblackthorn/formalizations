module

public import ConductorDescent.Applications.TripleOrbits
import Mathlib.Data.Finset.Powerset

/-!
# All affine classes of the smallest mask

The retained images are distinct, with the translation fixed
by the centre. They exhaust the required three binomial
coefficients.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

private def weights : Finset ℕ := {4, 5, 9}

private def allMasks : Finset Part :=
  weights.biUnion fun k => Finset.univ.powersetCard k

private def move (x : ((_ : ℕ) × ℕ) × ZMod 29) : Part := pull 1 x.2 (dilate x.1)

private theorem full : allMasks.card = 350259 * 29 := by
  have hp : (↑weights : Set ℕ).PairwiseDisjoint
      (fun k => (Finset.univ : Part).powersetCard k) := by
    intro k _ l _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne ((Finset.mem_powersetCard.mp hx).2.symm.trans (Finset.mem_powersetCard.mp hy).2)
  rw [allMasks, Finset.card_biUnion hp]
  simp only [Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  decide +kernel

private theorem mem_all {S : Part} (h : Tiny S) : S ∈ allMasks := by
  have hs : S.card ∈ weights := by simpa [weights, Tiny] using h
  exact Finset.mem_biUnion.mpr ⟨_, hs, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩

private theorem move_inj {x y : ((_ : ℕ) × ℕ) × ZMod 29}
    (hr : x.1 ∈ orbitSlots) (hs : y.1 ∈ orbitSlots) (he : move x = move y) : x = y := by
  have hu : (1 : ZMod 29) ≠ 0 := by decide
  have hg := congrArg (pull 1 (-y.2)) he
  unfold move at hg
  simp only [pull_twice, one_mul, neg_add_cancel, pull_id] at hg
  have hb := (dilate_tiny hr).origin hu (dilate_center hr) (dilate_center hs) hg
  rw [hb, pull_id] at hg
  rw [neg_add_eq_zero] at hb
  exact Prod.ext (dilate_inj hr hs hg) hb.symm

private theorem cover_images {α : Type*} (D : Finset α) (f : α × ZMod 29 → Part)
    (hf : ∀ x : α × ZMod 29, x.1 ∈ D → Tiny (f x))
    (he : ∀ x y : α × ZMod 29, x.1 ∈ D → y.1 ∈ D → f x = f y → x = y)
    (hd : D.card = 350259) (S : Part) (hs : Tiny S) :
    ∃ x, x.1 ∈ D ∧ f x = S := by
  let pairs := D ×ˢ (Finset.univ : Part)
  have ha (x) (hx : x ∈ pairs) : x.1 ∈ D := (Finset.mem_product.mp hx).1
  have hi : Set.InjOn f ↑pairs := fun x hx y hy => he x y (ha x hx) (ha y hy)
  have hsub : pairs.image f ⊆ allMasks := by
    intro Y hY
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hY
    exact mem_all (hf x (ha x hx))
  have hcard : (pairs.image f).card = allMasks.card := by
    rw [Finset.card_image_of_injOn hi]
    unfold pairs
    rw [Finset.card_product, hd, Finset.card_univ, ZMod.card, full]
  have hem := Finset.eq_of_subset_of_card_le hsub hcard.ge
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hem.symm ▸ mem_all hs : S ∈ pairs.image f)
  exact ⟨x, ha x hx, he⟩

theorem Tiny.cover {S : Part} (h : Tiny S) :
    ∃ i < 12554, ∃ a b : ZMod 29, a ≠ 0 ∧ pull a b (seed i) = S := by
  have hm (x) (hx : x.1 ∈ orbitSlots) : Tiny (move x) := by
    unfold Tiny move
    rw [pull_card (by decide : (1 : ZMod 29) ≠ 0)]
    exact dilate_tiny hx
  obtain ⟨x, hx, he⟩ :=
    cover_images orbitSlots move hm (fun _ _ => move_inj) orbit_count S h
  refine ⟨_, orbit_index hx, _, 2 ^ x.1.1 * x.2, power_ne x.1.1, ?_⟩
  rw [← he, move, dilate, pull_twice, mul_one, add_zero]

theorem Reduced.cover {S : Part} (h : Reduced S) : ∃ i < 12554, seed i = S := by
  obtain ⟨i, hi, _, _, ha, he⟩ := h.tiny.cover
  exact ⟨i, hi, (seed_reduced hi).unique h ha he⟩

end ConductorDescent.Triples
