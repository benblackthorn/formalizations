module

public import ConductorDescent.Applications.SlotMasks
import ConductorDescent.Applications.EdgeCount

/-!
# Directed differences and right lags

The contribution of a slot pair at lag `t` is the number of its
ordered site pairs with difference `-t`. Summing these fibre sizes
counts the physical products at the specified label.
-/

public section

namespace ConductorDescent

variable {n r L : ℕ} [NeZero n] {A : CyclicTime n → ℂ}

theorem slot_contribution (s : CycleSlots (completedRow A) L r) (t : ZMod n) (z : ℂ) :
    ∑ e ∈ incidences s.label z, differenceCount (slotMask s e.1) (slotMask s e.2) (-t) =
      occurrences (fun x => (A x * star (A (x * Multiplicative.ofAdd t))) ^ L) z := by
  let f (x : CyclicTime n) := s.slot (some x)
  have he (e : Fin r × Fin r) :
      differenceCount (slotMask s e.1) (slotMask s e.2) (-t) =
        (Finset.univ.filter fun x => (f x, f (x * Multiplicative.ofAdd t)) = e).card :=
    edge_count f t e
  simp_rw [he]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp only [occurrences, incidences, Finset.mem_filter, Finset.mem_univ, true_and,
    f, ← s.value, mul_pow, star_pow]
  rfl

end ConductorDescent
