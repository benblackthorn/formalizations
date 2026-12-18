module

public import ConductorDescent.Applications.TwinKept
public import ConductorDescent.Applications.TwinSupply
import ConductorDescent.Applications.TwinTotal
import Mathlib.Data.Fintype.Powerset

/-!
# An upper bound for normalized placements

A trit position decodes to only one triple. Counting all
eligible positions in the disjoint address intervals gives
the required upper bound by subadditivity.
-/

public section

namespace ConductorDescent.Twin

open Motion DigitCheck

/-- All normalized placements in the full product. -/
@[expose]
noncomputable def placements : Finset Triple := by
  classical
  exact (@Finset.univ Triple (Fintype.ofFinite _)).filter fun x =>
    Normal x.1 ∧ Placed x.1 x.2.1 x.2.2

private noncomputable def part (a w : ℕ) : Finset Triple := by
  classical
  exact placements.filter fun x => ∃ p < w, seed (a + p) = x.1

variable {x : Triple} {a w n : ℕ}

theorem mem_placements : x ∈ placements ↔ Normal x.1 ∧ Placed x.1 x.2.1 x.2.2 := by
  classical
  simp [placements]

private theorem mem_part : x ∈ part a w ↔
    x ∈ placements ∧ ∃ p < w, seed (a + p) = x.1 := by
  classical
  simp [part]

private theorem bound (h : Budget a w n) : (part a w).card ≤ n := by
  induction h with
  | @piece a w d n hc hg =>
    have hv := verified hc hg.2.2
    let candidates := (Finset.range OddCatalog.width).filter fun i => (eligible a w d).testBit i
    have hsub : part a w ⊆ candidates.image (result a w d) := by
      rintro ⟨L, S, D⟩ he
      rw [mem_part, mem_placements] at he
      change (Normal L ∧ Placed L S D) ∧ (∃ p < w, seed (a + p) = L) at he
      obtain ⟨⟨_, hi⟩, p, hp, rfl⟩ := he
      obtain ⟨q, hq, hh, heq⟩ := hi.kept hp hv.1
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hh⟩, heq⟩
    rw [← hv.2, OddCatalog.pop_count]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  | @append a w n r m h g ih ig =>
    have hsub : part a (w + r) ⊆ part a w ∪ part (a + w) r := by
      intro y hy
      rw [mem_part] at hy
      rw [Finset.mem_union, mem_part, mem_part]
      obtain ⟨ht, p, hp, he⟩ := hy
      by_cases hh : p < w
      · exact .inl ⟨ht, _, hh, he⟩
      refine .inr ⟨ht, p - w, by omega, ?_⟩
      rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)]
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add ih ig))

theorem upper : placements.card ≤ 59803 := by
  apply le_trans _ (bound total_count)
  apply Finset.card_le_card
  intro y hy
  have hn := (mem_placements.mp hy).1
  obtain ⟨i, hi, a, b, ha, he⟩ := normalize hn.card
  refine mem_part.mpr ⟨hy, i, hi, ?_⟩
  rw [Nat.zero_add]
  exact (hn.unique (normal_seed hi) ha he).symm

end ConductorDescent.Twin
