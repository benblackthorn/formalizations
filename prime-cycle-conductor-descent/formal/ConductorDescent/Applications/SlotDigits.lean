module

public import ConductorDescent.Applications.CycleSlots
public import ConductorDescent.Statements.CyclicPairs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import ConductorDescent.Applications.RatioOrder
import ConductorDescent.Applications.RootPowers

/-!
# Labels modulo twenty-five

Suppose a row over the 5^(n+3)-th roots has conductor 5^(n+3).
Raising each entry to the power 5^(n+1) gives labels modulo 25.
The marked slot has digit zero, and some digit is prime to five.
-/

public section

namespace ConductorDescent

variable {n : ℕ} {A : CyclicTime 29 → ℂ}

private theorem slot_order (ha : IsRow (5 ^ (n + 3)) A)
    (s : CycleSlots (completedRow A) (5 ^ (n + 1)) 6) : IsRow 25 s.label := by
  intro i
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter
    fun x => s.slot x = i).card by rw [s.five]; decide)
  change s.label i ^ 25 = 1
  rw [← (Finset.mem_filter.mp hx).2, ← s.value, ← pow_mul, show 25 = 5 ^ 2 from rfl,
    ← pow_add]
  cases x with
  | none => exact one_pow _
  | some x => exact ha x

private theorem unit_digit {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 25)
    (hc : rowConductor A = 5 ^ (n + 3))
    (s : CycleSlots (completedRow A) (5 ^ (n + 1)) 6)
    (u : Fin 6 → Fin 25) (hu : ∀ i, s.label i = ζ ^ (u i).val) :
    ∃ i, ¬ 5 ∣ (u i).val := by
  by_contra! h
  have he : IsRow (5 ^ (n + 2)) A := by
    intro x
    obtain ⟨d, hd⟩ := h (s.slot (some x))
    change completedRow A (some x) ^ 5 ^ (n + 2) = 1
    rw [pow_succ 5 (n + 1), pow_mul, s.value, hu, hd, ← pow_mul,
      Nat.mul_right_comm, pow_mul, show ζ ^ (5 * 5) = 1 from hζ.pow_eq_one, one_pow]
  have hl := Nat.le_of_dvd (by exact pow_pos (by decide) _) (conductor_dvd_alphabet he)
  rw [hc] at hl
  exact (Nat.pow_lt_pow_right (by decide : 1 < 5) (Nat.lt_succ_self (n + 2))).not_ge hl

theorem slot_digits {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 25)
    (ha : IsRow (5 ^ (n + 3)) A) (hc : rowConductor A = 5 ^ (n + 3))
    (s : CycleSlots (completedRow A) (5 ^ (n + 1)) 6) :
    ∃ u : Fin 6 → Fin 25, (∀ i, s.label i = ζ ^ (u i).val) ∧
      u (s.slot none) = 0 ∧ ∃ i, ¬ 5 ∣ (u i).val := by
  obtain ⟨u, hu⟩ := row_exponents hζ (slot_order ha s)
  refine ⟨u, hu, ?_, unit_digit hζ hc s u hu⟩
  apply Fin.ext
  apply hζ.pow_inj (u _).isLt (Fin.isLt 0)
  rw [← hu, ← s.value]
  exact (one_pow _).trans (pow_zero ζ).symm

end ConductorDescent
