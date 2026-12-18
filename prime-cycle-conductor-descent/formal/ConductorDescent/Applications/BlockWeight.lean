module

public import ConductorDescent.Applications.ColorFibres
import Mathlib.Tactic.IntervalCases

/-!
# Energy from label imbalances modulo five

For a marked slot the four signs sum to an even number between
minus four and four. For a single ordinary slot the sum is odd.
For two equal slots the five pairs are either all opposite or all
equal. In each case the reduction modulo five determines the
contribution to the energy identity.
-/

public section

namespace ConductorDescent

/-- Contribution of a label occupying 4, 5 or 10 physical sites. -/
@[expose]
def blockWeight (m : ℕ) (s : ℤ) : ℤ :=
  let small := s % 5 = 1 ∨ s % 5 = 4
  if m = 4 then if s % 5 = 0 then 20 else if small then 4 else 16
  else if m = 5 then if s % 5 = 0 then 0 else if small then 24 else 16
  else if s % 5 = 0 then 0 else if small then 64 else 96

private theorem weight_table {m n : ℕ} {k : ℤ}
    (h : (m = 4 ∧ n = 4 ∧ k = 1) ∨ (m = 5 ∧ n = 5 ∧ k = 1) ∨
      (m = 10 ∧ n = 5 ∧ (k = 0 ∨ k = 2))) (j : ℕ) (hj : j ≤ n) :
    blockWeight m ((2 * j - n : ℤ) * k) =
      5 * ((n : ℤ) * k ^ 2) - ((2 * j - n : ℤ) * k) ^ 2 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ <;>
    interval_cases j <;> decide

variable {W : CyclicTime 24 → ℂ}

private theorem signs_range (S : Finset ℂ) (k : ℤ)
    (h : ∀ z ∈ S, imbalance W z = k ∨ imbalance W z = -k) :
    ∃ j ≤ S.card, ∑ z ∈ S, imbalance W z = (2 * j - S.card : ℤ) * k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨j, hj, he⟩ := ih fun z hz => h z (Finset.mem_insert_of_mem hz)
    rw [Finset.card_insert_of_notMem hx, Finset.sum_insert hx, he]
    rcases h _ (Finset.mem_insert_self x _) with hp | hn
    · refine ⟨j + 1, Nat.succ_le_succ hj, ?_⟩
      rw [hp]
      push_cast
      ring
    · refine ⟨j, by omega, ?_⟩
      rw [hn]
      push_cast
      ring

theorem weight_of_signs {u : ℂ} (k : ℤ)
    (h : let m := occurrences (fifthWord W) u
         let n := (colorSet W u).card
         (m = 4 ∧ n = 4 ∧ k = 1) ∨ (m = 5 ∧ n = 5 ∧ k = 1) ∨
         (m = 10 ∧ n = 5 ∧ (k = 0 ∨ k = 2)))
    (hs : ∀ z ∈ colorSet W u, imbalance W z = k ∨ imbalance W z = -k) :
    blockWeight (occurrences (fifthWord W) u) (imbalance (fifthWord W) u) =
      5 * colorEnergy W u - imbalance (fifthWord W) u ^ 2 := by
  have he : colorEnergy W u = ((colorSet W u).card : ℤ) * k ^ 2 := by
    rw [colorEnergy, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases hs z hz with hp | hn
    · rw [hp]
    rw [hn, neg_sq]
  obtain ⟨j, hj, eq⟩ := signs_range _ _ hs
  rw [← color_sum, eq, he]
  exact weight_table h j hj

end ConductorDescent
