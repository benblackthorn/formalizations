module

public import ConductorDescent.Further.Marked
import ConductorDescent.Interval.PrimePowers
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Boundary.Splitting
import ConductorDescent.Boundary.Shortage

/-!
# Single rows of length forty-four

The completed length is 45. The proof needs no group law on the time sites.
-/

public section

namespace ConductorDescent

open Boundary Further ConductorDescent.Interval

universe u

/-- The prime is three or five and the ratio conductor detects all
sufficient powers of that prime. -/
theorem row_at_forty_four :
  ∀ (p a : ℕ) (G : Type u) [Fintype G],
    p.Prime → Odd p → 1 ≤ a → Fintype.card G = 44 →
    ∀ W : G → ℂ, IsRow (p ^ a) W → rowSum W = -1 →
      (p = 3 ∨ p = 5) ∧ SplitsIntoCycles (45 / p) p (completedRow W) ∧
      (∀ x, ∃ z : ↥(ratioGroup W), ((z : ℂˣ) : ℂ) = W x) ∧
      ∃ b : ℕ, 1 ≤ b ∧ b ≤ a ∧ rowConductor W = p ^ b ∧
        ∀ j : ℕ, IsRow (p ^ j) W ↔ b ≤ j := by
  intro p a G _ pp odd _ size W letters sum
  have lo := odd_ge_three pp odd
  have pos := pow_pos pp.pos a
  let : NeZero p := ⟨pp.ne_zero⟩
  obtain ⟨row, zero⟩ := completed_zero letters sum
  have card : Fintype.card (Option G) = 45 := by rw [Fintype.card_option, size]
  have dvd := prime_power_length pos pp ⟨a, rfl⟩ (letters_rowBag _ row) zero
  rw [card_rowBag, card] at dvd
  have alternatives : p = 3 ∨ p = 5 := by
    rw [show 45 = 3 ^ 2 * 5 by decide] at dvd
    rcases pp.dvd_mul.mp dvd with left | right
    · exact .inl ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (pp.dvd_of_dvd_pow left))
    · exact .inr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_five).mp right)
  have split := prime_power_cycles pos pp ⟨a, rfl⟩ row zero
    (card.trans (Nat.div_mul_cancel dvd).symm)
  have entries := entries_in_ratios lo pos letters split
  obtain ⟨b, le, eq⟩ :=
    (Nat.dvd_prime_pow pp).mp ((row_iff_conductor entries).mp letters)
  have low : 1 ≤ b := by
    by_contra! bad
    have hd := prime_dvd_conductor lo split
    rw [eq, show b = 0 by omega, pow_zero] at hd
    exact pp.not_dvd_one hd
  refine ⟨alternatives, split, entries, b, low, le, eq, fun j => ?_⟩
  rw [row_iff_conductor entries, eq, Nat.pow_dvd_pow_iff_le_right pp.one_lt]

end ConductorDescent
