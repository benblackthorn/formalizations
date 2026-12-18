module

public import ConductorDescent.Interval.LastTotals

/-!
# Excluding twenty-eight agreements

The agreement total permits at most eight lags with
twenty-eight agreements. Counting a single ordinary ratio
modulo eleven forces this number to be zero. The remaining
two agreement counts determine a short interval for the
number of large lags.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {G : Type u} [Fintype G] [Group G] {h g : G → ℕ}

theorem eliminate (n : Fintype.card G = 26) (upper : (∑ t ∈ off G, h t) ≤ 440)
    (total : (∑ t ∈ off G, g t) = 152)
    (local_counts : ∀ t ∈ off G, (h t = 28 ∧ g t = 4) ∨
      ((h t = 12 ∨ h t = 34) ∧ ∃ j, g t = 3 + 11 * j)) :
    ∀ t ∈ off G, h t = 12 ∨ h t = 34 := by
  have size : (off G).card = 25 := by rw [off_card, n]
  have base (t) (ht : t ∈ off G) :
      12 + 16 * (if h t = 28 then 1 else 0) ≤ h t := by
    have := local_counts t ht
    split <;> omega
  have mod_eq (t) (ht : t ∈ off G) :
      g t = 3 + (if h t = 28 then 1 else 0) + 11 * (g t / 11) := by
    rcases local_counts t ht with ⟨a, b⟩ | ⟨a, j, b⟩ <;> split <;> omega
  have bound := sum_le_sum base
  have eq := sum_congr rfl mod_eq
  rw [sum_add_distrib, sum_const, size, smul_eq_mul, ← mul_sum, sum_boole,
    Nat.cast_id] at bound
  rw [total, sum_add_distrib, sum_add_distrib, sum_const, size, smul_eq_mul, sum_boole,
    ← mul_sum, Nat.cast_id] at eq
  have none : ((off G).filter fun t => h t = 28).card = 0 := by omega
  intro t ht
  rcases local_counts t ht with ⟨a, _⟩ | ⟨a, _⟩
  · have hit : t ∈ (off G).filter (fun t => h t = 28) := mem_filter.mpr ⟨ht, a⟩
    exact False.elim (notMem_empty t (card_eq_zero.mp none ▸ hit))
  exact a

theorem high_count (n : Fintype.card G = 26) (lower : 344 ≤ (∑ t ∈ off G, h t))
    (upper : (∑ t ∈ off G, h t) ≤ 440) (two : ∀ t ∈ off G, h t = 12 ∨ h t = 34) :
    2 ≤ ((off G).filter (fun t => 34 ≤ h t)).card ∧
      ((off G).filter (fun t => 34 ≤ h t)).card ≤ 6 := by
  have eq (t) (ht : t ∈ off G) : h t = 12 + 22 * (if 34 ≤ h t then 1 else 0) := by
    have := two t ht
    split <;> omega
  have total := sum_congr rfl eq
  rw [sum_add_distrib, sum_const, off_card, n, smul_eq_mul, ← mul_sum, sum_boole,
    Nat.cast_id] at total
  rw [total] at lower upper
  omega

end ConductorDescent.Interval.Last
