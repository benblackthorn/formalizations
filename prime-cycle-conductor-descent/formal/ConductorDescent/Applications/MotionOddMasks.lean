module

public import ConductorDescent.Applications.MotionInventory

/-!
# Counting odd heights

Reduction modulo four retains both the parity of a height
and whether a displacement crosses parity classes.
-/

public section

namespace ConductorDescent.Motion

/-- The set of sites of odd height. -/
@[expose]
def oddSites (U : Heights) : Finset (ZMod 29) :=
  Finset.univ.filter fun i => U (Multiplicative.ofAdd i) % 2 = 1

/-- Number of parity crossings under a shift. -/
@[expose]
def crossing (S : Finset (ZMod 29)) (t : ZMod 29) : ℕ :=
  ∑ i, if (i ∈ S ↔ i + t ∈ S) then 0 else 1

variable {U V : Heights}

theorem odd_mem {i : ZMod 29} : i ∈ oddSites U ↔ Odd (U (Multiplicative.ofAdd i)) := by
  simp [oddSites, Int.odd_iff]

private def test (x : ℤ) : ℕ := if x % 2 = 1 then 1 else 0

private theorem mask_count (U : Heights) :
    (∑ i, test (U i % 4)) = (oddSites U).card := by
  rw [← Multiplicative.ofAdd.sum_comp, oddSites, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold test
  split <;> split <;> omega

private theorem parity (x y : ℤ) :
    test ((x - y) % 4) = if (x % 2 = 1 ↔ y % 2 = 1) then 0 else 1 := by
  unfold test
  split <;> split <;> omega

private theorem crossing_count (U : Heights) (t : ZMod 29) :
    (∑ i, test (difference U (Multiplicative.ofAdd t) i % 4)) =
    crossing (oddSites U) t := by
  rw [← Multiplicative.ofAdd.sum_comp, crossing]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [difference, ← ofAdd_add, odd_mem, Int.odd_iff]
  exact parity _ _

theorem Counts.parity_counts (h : Counts 4 U V) :
    5 ∣ (oddSites U).card ∧ 5 ∣ (oddSites V).card ∧
      ∀ t, 5 ∣ crossing (oddSites U) t + crossing (oddSites V) t := by
  rw [← mask_count, ← mask_count]
  refine ⟨h.first test rfl, h.second test rfl, fun t => ?_⟩
  rw [← crossing_count, ← crossing_count]
  exact h.lags test rfl _

end ConductorDescent.Motion
