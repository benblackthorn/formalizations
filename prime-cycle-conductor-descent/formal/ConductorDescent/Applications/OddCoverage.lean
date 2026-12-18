module

public import ConductorDescent.Applications.OddDistinct
import Mathlib.Data.Finset.Powerset

/-!
# Complete coverage of the odd masks

The distinct retained images have the sum of the five required
binomial coefficients as cardinality. Each has an allowed size,
so every allowed mask is an affine image of a proposed row.
-/

public section

namespace ConductorDescent.OddCatalog

private def sizes : Finset ℕ := {5, 10, 15, 20, 25}

private def universeMasks : Finset (Finset (ZMod 29)) :=
  sizes.biUnion fun k => Finset.univ.powersetCard k

private theorem full_count : universeMasks.card = 3715389 * 29 := by
  have hp : (↑sizes : Set ℕ).PairwiseDisjoint
      (fun k => (Finset.univ : Finset (ZMod 29)).powersetCard k) := by
    intro k _ l _ hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne ((Finset.mem_powersetCard.mp hx).2.symm.trans (Finset.mem_powersetCard.mp hy).2)
  rw [universeMasks, Finset.card_biUnion hp]
  simp only [Finset.card_powersetCard, Finset.card_univ, ZMod.card]
  decide +kernel

private theorem member {S : Finset (ZMod 29)} (h : Allowed S) : S ∈ universeMasks := by
  have hs : S.card ∈ sizes := by
    simp only [sizes, Finset.mem_insert, Finset.mem_singleton]
    unfold Allowed at h
    omega
  exact Finset.mem_biUnion.mpr ⟨_, hs, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩

private theorem image_all {α : Type*} (D : Finset α)
    (f : α × ZMod 29 → Finset (ZMod 29))
    (hf : ∀ x : α × ZMod 29, x.1 ∈ D → Allowed (f x))
    (he : ∀ x y : α × ZMod 29, x.1 ∈ D → y.1 ∈ D → f x = f y → x = y)
    (hd : D.card = 3715389) (S : Finset (ZMod 29)) (hs : Allowed S) :
    ∃ x, x.1 ∈ D ∧ f x = S := by
  let pairs := D ×ˢ (Finset.univ : Finset (ZMod 29))
  have ha (x) (hx : x ∈ pairs) : x.1 ∈ D := (Finset.mem_product.mp hx).1
  have hi : Set.InjOn f ↑pairs := fun x hx y hy => he x y (ha x hx) (ha y hy)
  have hsub : pairs.image f ⊆ universeMasks := by
    intro Y hY
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hY
    exact member (hf x (ha x hx))
  have hcard : (pairs.image f).card = universeMasks.card := by
    rw [Finset.card_image_of_injOn hi]
    unfold pairs
    rw [Finset.card_product, hd, Finset.card_univ,
      ZMod.card, full_count]
  have hem := Finset.eq_of_subset_of_card_le hsub hcard.ge
  obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (hem.symm ▸ member hs : S ∈ pairs.image f)
  exact ⟨x, ha x hx, heq⟩

theorem coverage {S : Finset (ZMod 29)} (h : Allowed S) :
    ∃ i < width, ∃ a b : ZMod 29, a ≠ 0 ∧ S = pull a b (sites i) := by
  have hm (x) (hx : x.1 ∈ slots) : Allowed (moved x) := by
    unfold Allowed moved
    rw [pull_card (by decide : (1 : ZMod 29) ≠ 0)]
    exact base_allowed hx
  obtain ⟨x, hx, he⟩ := image_all slots moved hm (fun _ _ => different) slot_count S h
  refine ⟨_, (slot_bounds hx).2, _, 2 ^ x.1.1 * x.2, power_ne x.1.1, ?_⟩
  rw [← he, moved, base, pull_twice, mul_one, add_zero]

end ConductorDescent.OddCatalog
