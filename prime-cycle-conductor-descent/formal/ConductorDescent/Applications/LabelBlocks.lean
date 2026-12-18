module

public import ConductorDescent.Applications.BlockSpectrum
public import ConductorDescent.Applications.CycleSlots
public import ConductorDescent.Statements.CyclicPairs
import ConductorDescent.Applications.CycleOccurrences

/-!
# Physical blocks at an exponent divisible by five

Removing the correction punctures only the identity block. All
other labels have physical multiplicity divisible by five.
-/

public section

namespace ConductorDescent

variable {G : Type*} [Fintype G]

/-- Labels occurring in a physical row. -/
@[expose]
noncomputable def rowLabels (L : ℕ) (W : G → ℂ) : Finset ℂ :=
  Finset.univ.image fun i => W i ^ L

/-- The sites carrying a particular label. -/
@[expose]
noncomputable def labelBlock (L : ℕ) (W : G → ℂ) (z : ℂ) : Finset G :=
  Finset.univ.filter fun i => W i ^ L = z

/-- All physical sites of one powered label. -/
@[expose]
noncomputable def physicalBlock (A : CyclicTime 29 → ℂ) (L : ℕ) (z : ℂ) : Finset (ZMod 29) :=
  labelBlock L (A ∘ Multiplicative.ofAdd) z

variable {r L : ℕ} {A : CyclicTime 29 → ℂ} {z : ℂ}

theorem label_size (h : SplitsIntoCycles r 5 (completedRow A)) (hl : 5 ∣ L)
    (hm : (physicalBlock A L z).Nonempty) (hn : ∃ x, A x ^ L ≠ z) :
    BlockSize (physicalBlock A L z) := by
  obtain ⟨x, hx⟩ := hn
  refine ⟨Finset.card_pos.mpr hm, ?_, ?_⟩
  · have ne : x.toAdd ∉ physicalBlock A L z := fun h => hx (Finset.mem_filter.mp h).2
    simpa only [ZMod.card] using Finset.card_lt_univ_of_notMem ne
  have he := slot_count h hl z
  rw [occurrences_sum, Fintype.sum_option, ← Multiplicative.ofAdd.sum_comp] at he
  change 5 ∣ (if completedRow A none ^ L = z then 1 else 0) +
    (∑ x : ZMod 29, if A (Multiplicative.ofAdd x) ^ L = z then 1 else 0) at he
  rw [physicalBlock, labelBlock, Finset.card_filter]
  split at he
  · exact Or.inr (by rw [Nat.add_comm]; exact he)
  exact Or.inl (by rw [zero_add] at he; exact he)

end ConductorDescent
