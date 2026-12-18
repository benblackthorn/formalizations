module

public import ConductorDescent.Applications.LabelBlocks
public import ConductorDescent.Applications.DifferenceCounts
import ConductorDescent.Applications.EdgeCount

/-!
# Grouping equal labels before counting

Use an ordered pair of actual label values as the product index.
When a bin has just one such product, its lag counts are precisely
the counts in the difference table of the two blocks.
-/

public section

namespace ConductorDescent

/-- The distinct full block products at a prescribed ratio. -/
noncomputable def blockBin (A : CyclicTime 29 → ℂ) (L : ℕ) (z : ℂ) : Finset (ℂ × ℂ) :=
  let D := rowLabels L A
  (D ×ˢ D).filter fun p => p.1 * star p.2 = z

variable {A : CyclicTime 29 → ℂ} {L : ℕ} {z : ℂ} {p : ℂ × ℂ}

theorem mem_blockBin : p ∈ blockBin A L z ↔
    ((∃ x, A x ^ L = p.1) ∧ (∃ y, A y ^ L = p.2)) ∧ p.1 * star p.2 = z := by
  simp only [blockBin, rowLabels, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
    Finset.mem_univ, true_and]

theorem edge_iff (x y : CyclicTime 29) :
    (A x * star (A y)) ^ L = z ↔ (A x ^ L, A y ^ L) ∈ blockBin A L z := by
  rw [mul_pow, ← star_pow, mem_blockBin]
  exact ⟨fun h => ⟨⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩, h⟩, And.right⟩

theorem empty_bin (h : blockBin A L z = ∅) (t : CyclicTime 29) :
    occurrences (fun x => (A x * star (A (x * t))) ^ L) z = 0 := by
  simp only [occurrences, edge_iff, h, Finset.notMem_empty, Finset.filter_false,
    Finset.card_empty]

theorem singleton_bin (h : blockBin A L z = {p}) (t : ZMod 29) :
    occurrences (fun x => (A x * star (A (x * Multiplicative.ofAdd t))) ^ L) z =
      differenceCount (physicalBlock A L p.1) (physicalBlock A L p.2) (-t) := by
  rw [physicalBlock, physicalBlock, labelBlock, labelBlock]
  simp only [Function.comp_apply]
  rw [edge_count (fun x => A x ^ L) t p]
  simp only [occurrences, edge_iff, h, Finset.mem_singleton]

end ConductorDescent
