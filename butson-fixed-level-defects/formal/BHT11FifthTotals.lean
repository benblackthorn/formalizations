module

public import BHT11FifthFibres

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/- Arithmetic on genuine sums. This file does not identify a physical
   rank with a sum, or compute either seed rank. -/
namespace Butson.PrimeClock.FifthCount

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Sum sector dimensions over all pairs of added Fourier frequencies. -/
@[expose] def total (r : ℕ) (m : ZMod ℓ → ℕ) : ℕ :=
  ∑ a : Word ℓ r, ∑ b : Word ℓ r, m (label a b)

/-- Remove the row and column phases at order `25·5^r`. -/
@[expose] def dephase (r n : ℕ) : ℕ := n - (2 * (25 * 5 ^ r) - 1)

theorem profile (r : ℕ) (m : ZMod 5 → ℕ) (l : ℕ) (h0 : m 0 = l + 25)
    (hn : ∀ τ, τ ≠ 0 → m τ = l) :
    total r m = (l + 5) * (5 ^ r) ^ 2 + 20 * 5 ^ r := by
  have each (a b : Word 5 r) :
      m (label a b) = l + 25 * (if label a b = 0 then 1 else 0) := by
    by_cases h : label a b = 0
    · rw [ite_eq_left h, h, h0, mul_one]
    · rw [ite_eq_right h, hn _ h, mul_zero, add_zero]
  have split : total r m = l * (5 ^ r) ^ 2 + 25 * multiplicity (ℓ := 5) r 0 := by
    unfold total multiplicity row
    simp only [each, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, word_card, Nat.cast_id]
    ring
  have bonus : 25 * multiplicity (ℓ := 5) r 0 = 5 * ((5 ^ r) ^ 2 + 4 * 5 ^ r) := by
    rw [← (fibre_counts r).1]
    ring
  rw [split, bonus]
  ring

theorem assemble (r : ℕ) (E J : ZMod 5 → ℕ)
    (e0 : E 0 = 113) (j0 : J 0 = 89)
    (e : ∀ τ, τ ≠ 0 → E τ = 88) (j : ∀ τ, τ ≠ 0 → J τ = 64) :
    total r E = 93 * (5 ^ r) ^ 2 + 20 * 5 ^ r ∧
    total r J = 69 * (5 ^ r) ^ 2 + 20 * 5 ^ r ∧
    dephase r (total r E) = 93 * (5 ^ r) ^ 2 - 30 * 5 ^ r + 1 ∧
    dephase r (total r J) = 69 * (5 ^ r) ^ 2 - 30 * 5 ^ r + 1 ∧
    dephase r (total r E) - dephase r (total r J) = 24 * (5 ^ r) ^ 2 := by
  have he : total r E = 93 * (5 ^ r) ^ 2 + 20 * 5 ^ r :=
    profile r E 88 e0 e
  have hj : total r J = 69 * (5 ^ r) ^ 2 + 20 * 5 ^ r :=
    profile r J 64 j0 j
  have ht : 1 ≤ (5 : ℕ) ^ r := Nat.pow_pos (by decide)
  have hsq : (5 : ℕ) ^ r ≤ (5 ^ r) ^ 2 := by
    simpa only [mul_one, pow_two] using Nat.mul_le_mul_left ((5 : ℕ) ^ r) ht
  refine ⟨he, hj, ?_⟩
  unfold dephase
  rw [he, hj]
  let t : ℕ := 5 ^ r
  have low : 30 * t ≤ 69 * t ^ 2 := Nat.mul_le_mul (by decide) hsq
  have one : 1 ≤ 2 * (25 * t) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (by decide) ht)
  have strip (n : ℕ) (hn : 30 * t ≤ n) :
      n + 20 * t - (2 * (25 * t) - 1) = n - 30 * t + 1 := by
    have add : n + 20 * t = (n - 30 * t + 1) + (2 * (25 * t) - 1) := by
      calc
        _ = (n - 30 * t + 30 * t) + 20 * t := by rw [Nat.sub_add_cancel hn]
        _ = n - 30 * t + 2 * (25 * t) := by ring
        _ = _ := by
          rw [Nat.add_assoc (n - 30 * t) 1, Nat.add_comm 1, Nat.sub_add_cancel one]
    exact (congrArg (fun z : ℕ => z - (2 * (25 * t) - 1)) add).trans
      (Nat.add_sub_cancel _ _)
  have e' := strip (93 * t ^ 2)
    (low.trans (Nat.mul_le_mul_right _ (by decide : (69 : ℕ) ≤ 93)))
  have j' := strip (69 * t ^ 2) low
  refine ⟨e', j', ?_⟩
  have more : 93 * t ^ 2 - 30 * t + 1 = 24 * t ^ 2 + (69 * t ^ 2 - 30 * t + 1) := by
    have add : 93 * t ^ 2 = (24 * t ^ 2 + (69 * t ^ 2 - 30 * t)) + 30 * t := by
      rw [Nat.add_assoc, Nat.sub_add_cancel low]
      ring
    rw [add, Nat.add_sub_cancel, Nat.add_assoc]
  exact (congrArg₂ (fun x y : ℕ => x - y) (e'.trans more) j').trans
    (Nat.add_sub_cancel _ _)

end Butson.PrimeClock.FifthCount
