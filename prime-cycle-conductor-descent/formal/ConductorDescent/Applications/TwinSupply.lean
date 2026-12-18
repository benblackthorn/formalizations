module

public import ConductorDescent.Applications.TwinNormal
import ConductorDescent.Applications.OddCoverage
import ConductorDescent.Applications.TwinTotal

/-!
# Exhausting the possible ten-sets

Assign each proposed representative an earlier roster
address. Its orbit determines the representative uniquely.
Equality of the two list sizes proves exhaustiveness.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

open OddCatalog

private def supply : Finset ℕ := (Finset.range width).filter fun i => tens.testBit i

private theorem assigned (i : ℕ) (hi : i < 24739) :
    ∃ j ∈ supply, ∃ a : ZMod 29, a ≠ 0 ∧ seed i = pull a 0 (sites j) := by
  have h := normal_seed hi
  obtain ⟨j, hj, a, b, ha, he⟩ := coverage h.allowed
  obtain rfl := pull_origin (permitted hj) ha (centred hj) h.center he.symm
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩, a, ha, he⟩
  apply (Triples.bit_size hj (by decide : 10 < 30)).mpr
  change (sites j).card = 10
  rw [← pull_card ha 0, ← he, h.card]

private theorem exists_seed (j : ℕ) (hj : j ∈ supply) :
    ∃ i < 24739, ∃ a : ZMod 29, a ≠ 0 ∧ seed i = pull a 0 (sites j) := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  choose! f hf hg using assigned
  have hi : Set.InjOn f (Finset.range 24739) := by
    intro i hi k hk he
    have hi' := Finset.mem_range.mp hi
    have hk' := Finset.mem_range.mp hk
    obtain ⟨a, ha, hx⟩ := hg i hi'
    obtain ⟨b, hb, hy⟩ := hg k hk'
    apply distinct total_count hi' hk'
    apply (normal_seed hi').unique (normal_seed hk') (mul_ne_zero (inv_ne_zero ha) hb)
      (b := 0)
    rw [hx, hy, he, pull_twice, mul_zero, add_zero, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hs : (Finset.range 24739).image f = supply := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hf i (Finset.mem_range.mp hi)
    rw [Finset.card_image_of_injOn hi, Finset.card_range, supply, ← pop_count, capacity]
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hs.symm ▸ hj : j ∈ (Finset.range 24739).image f)
  exact ⟨i, Finset.mem_range.mp hi, hg i (Finset.mem_range.mp hi)⟩

theorem normalize {L : Triples.Part} (h : L.card = 10) :
    ∃ i < 24739, ∃ a b : ZMod 29, a ≠ 0 ∧ pull a b L = seed i := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨j, hj, c, d, hc, he⟩ := coverage (S := L) (by rw [Allowed, h]; decide)
  have hs : j ∈ supply := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩
    apply (Triples.bit_size hj (by decide : 10 < 30)).mpr
    change (sites j).card = 10
    rw [← pull_card hc d, ← he, h]
  obtain ⟨i, hi, a, ha, hx⟩ := exists_seed j hs
  refine ⟨i, hi, c⁻¹ * a, c⁻¹ * -d, mul_ne_zero (inv_ne_zero hc) ha, ?_⟩
  rw [he, hx, pull_twice, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc,
    one_mul, one_mul, neg_add_cancel]

end ConductorDescent.Twin
