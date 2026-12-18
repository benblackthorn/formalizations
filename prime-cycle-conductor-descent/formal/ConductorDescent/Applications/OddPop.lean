module

public import ConductorDescent.Applications.OddColumns
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting bits by a small modulus

Select every sixteenth bit and reduce modulo 65535. Each
selected bit contributes one and fewer than 65535 can be
selected. Repeat for each possible remainder.
-/

public section

namespace ConductorDescent.OddCatalog

/-- Sum over the first n indices. -/
@[expose]
def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => total f n + f n

/-- The bits at multiples of sixteen, starting with bit zero. -/
@[expose]
def stripe (n : ℕ) : ℕ := (2 ^ (16 * n) - 1) / 65535

/-- Number of set bits among the candidate indices. -/
@[expose]
def pop (m : ℕ) : ℕ :=
  total (fun k => ((((m &&& space) >>> k) &&& stripe 8309) % 65535)) 16

theorem total_sum (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Finset.sum_range_succ]

private theorem stripe_step (n : ℕ) : stripe (n + 1) = 1 + 2 ^ 16 * stripe n := by
  have hp : 0 < 2 ^ (16 * n) := Nat.pow_pos (by decide)
  have he : 65535 * stripe n + 1 = 2 ^ (16 * n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      have ht := ih (Nat.pow_pos (by decide))
      rw [Nat.mul_succ, Nat.pow_add, ← ht]
      rw [stripe, Nat.mul_succ, Nat.pow_add, ← ht]
      omega
  rw [stripe, Nat.mul_succ, Nat.pow_add, ← he]
  omega

private theorem stripe_split (m n : ℕ) :
    m &&& stripe (n + 1) = (if m.testBit 0 then 1 else 0) +
      2 ^ 16 * ((m >>> 16) &&& stripe n) := by
  rw [← Nat.mod_add_div (m &&& stripe (n + 1)) (2 ^ 16),
    ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.and_mod_two_pow, stripe_step, Nat.add_mul_mod_self_left,
    Nat.shiftRight_eq_div_pow (1 + _), Nat.add_mul_div_left _ _ (by decide),
    show 1 / 2 ^ 16 = 0 by decide, zero_add, show 1 % 2 ^ 16 = 1 by decide,
    Nat.and_one_is_mod, Nat.testBit_zero, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 16)]
  simp only [decide_eq_true_eq]
  split <;> omega

private theorem stripe_sum (m n : ℕ) (hn : n < 65535) :
    (m &&& stripe n) % 65535 =
      ∑ t ∈ Finset.range n, if m.testBit (16 * t) then 1 else 0 := by
  induction n generalizing m with
  | zero => simp [stripe]
  | succ n ih =>
    have hh := ih (m >>> 16) (by omega)
    have hb := Finset.card_filter_le (Finset.range n)
      (fun t => (m >>> 16).testBit (16 * t) = true)
    rw [Finset.card_range, Finset.card_filter, ← hh] at hb
    rw [stripe_split, Finset.sum_range_succ', Nat.mul_zero]
    simp only [Nat.testBit_shiftRight, Nat.add_comm 16] at hh
    simp only [Nat.mul_succ]
    rw [← hh]
    split <;> omega

private theorem group_sum (f : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.range 16, ∑ t ∈ Finset.range n, f (k + 16 * t)) =
      ∑ i ∈ Finset.range (16 * n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ← ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, Nat.add_comm _ (16 * n)]

theorem pop_count (m : ℕ) :
    pop m = ((Finset.range width).filter fun i => m.testBit i).card := by
  rw [pop, total_sum, Finset.card_filter]
  simp_rw [stripe_sum _ 8309 (by decide), Nat.testBit_shiftRight]
  rw [group_sum (fun i => if (m &&& space).testBit i then 1 else 0)]
  symm
  calc
    _ = ∑ i ∈ Finset.range width, if (m &&& space).testBit i then 1 else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.testBit_and, space_bit (Finset.mem_range.mp hi), Bool.and_true]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono (by decide))
      intro i _ hi
      rw [Finset.mem_range] at hi
      rw [Nat.testBit_and]
      have hs : space.testBit i = false := by
        unfold space
        rw [Nat.testBit_two_pow_sub_one, decide_eq_false hi]
      simp only [hs, Bool.and_false, Bool.false_eq_true, ite_false]

end ConductorDescent.OddCatalog
