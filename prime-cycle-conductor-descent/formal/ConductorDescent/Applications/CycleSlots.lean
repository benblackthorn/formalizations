module

import ConductorDescent.Interval.Realization
public import ConductorDescent.Applications.SplitPairs
import ConductorDescent.Boundary.Roots

/-!
# Numbering the pentagons on occurrences

The slot assignment remembers which pentagon contains each entry.
Every power divisible by five is constant on each slot, even for a
pentagon with an arbitrary complex unit phase.
-/

public section

namespace ConductorDescent

variable {ι : Type*} [Fintype ι] {r L : ℕ} {W : ι → ℂ}

/-- A slot assignment and its label list. -/
structure CycleSlots (W : ι → ℂ) (L r : ℕ) where
  /-- Assign each occurrence to its cycle. -/
  slot : ι → Fin r
  /-- The common powered value on a cycle. -/
  label : Fin r → ℂ
  unit : ∀ i, ‖label i‖ = 1
  value : ∀ x, W x ^ L = label (slot x)
  five : ∀ i, (Finset.univ.filter fun x => slot x = i).card = 5

/-- Every pentagon decomposition gives such a slot assignment. -/
theorem cycle_slots (h : SplitsIntoCycles r 5 W) (hl : 5 ∣ L) :
    Nonempty (CycleSlots W L r) := by
  obtain ⟨c, hc, e, he⟩ := h
  obtain ⟨b, _⟩ := Interval.index_roots (Boundary.root_primitive 5 (by decide))
  let _ : Fintype ↥(roots 5) := Fintype.ofEquiv (Fin 5) b
  refine ⟨⟨fun x => (e.symm x).1, fun i => c i ^ L, fun i => by simp [norm_pow, hc],
    fun x => ?_, fun i => ?_⟩⟩
  · obtain ⟨⟨i, z⟩, rfl⟩ := e.surjective x
    rw [he, e.symm_apply_apply, mul_pow, show (z : ℂ) ^ L = 1 from
      Boundary.letter_of_dvd hl z.property, mul_one]
  · rw [Finset.card_filter, ← e.sum_comp, Fintype.sum_prod_type]
    simp only [e.symm_apply_apply, Finset.sum_const, Finset.card_univ,
      ← Fintype.card_congr b, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum,
      Fintype.sum_ite_eq', mul_one]

/-- Every label count is divisible by five, since it is a union of slots. -/
theorem slot_count (h : SplitsIntoCycles r 5 W) (hl : 5 ∣ L) (z : ℂ) :
    5 ∣ occurrences (fun x => W x ^ L) z := by
  obtain ⟨s⟩ := cycle_slots h hl
  let C := Finset.univ.filter fun i => s.label i = z
  have he := Finset.sum_card_fiberwise_eq_card_filter Finset.univ C s.slot
  simp only [s.five, Finset.sum_const, smul_eq_mul] at he
  have hv : occurrences (fun x => W x ^ L) z = C.card * 5 := by
    rw [he]
    simp only [occurrences, C, s.value, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hv]
  exact dvd_mul_left _ _

end ConductorDescent
