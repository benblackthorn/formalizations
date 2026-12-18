module

public import ConductorDescent.Applications.CoverTree
public import ConductorDescent.Applications.DifferenceSets
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A safe bit count for the pruning rule

Summing the five residues counts each position below thirty
at most once. Bits outside that range can only increase the
true size of the support.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

private def band : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 32 * band n

private theorem part (M n : ℕ) :
    M &&& band (n + 1) = (if M.testBit 0 then 1 else 0) +
      32 * ((M >>> 5) &&& band n) := by
  rw [← Nat.mod_add_div (M &&& band (n + 1)) (2 ^ 5),
    ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
    Nat.and_mod_two_pow, band, show 32 = 2 ^ 5 from rfl,
    Nat.add_mul_mod_self_left, Nat.shiftRight_eq_div_pow (1 + _),
    Nat.add_mul_div_left _ _ (by decide), show 1 / 2 ^ 5 = 0 by decide,
    zero_add, show 1 % 2 ^ 5 = 1 by decide, Nat.and_one_is_mod, Nat.testBit_zero,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 5)]
  simp only [decide_eq_true_eq]
  split <;> omega

private theorem residue (M n : ℕ) :
    (M &&& band n) % 31 ≤
    ∑ j ∈ Finset.range n, if M.testBit (5 * j) then 1 else 0 := by
  induction n generalizing M with
  | zero => simp [band]
  | succ n ih =>
    have hh := ih (M >>> 5)
    simp only [Nat.testBit_shiftRight, Nat.add_comm 5] at hh
    rw [part, Finset.sum_range_succ', Nat.mul_zero]
    simp only [Nat.mul_succ]
    split <;> omega

private theorem grouped (f : ℕ → ℕ) (n : ℕ) :
    (∑ r ∈ Finset.range 5, ∑ j ∈ Finset.range n, f (r + 5 * j)) =
      ∑ i ∈ Finset.range (5 * n), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ← ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, Nat.add_comm _ (5 * n)]

theorem recorded_bound {M : ℕ} {S T : Finset (ZMod 29)} (h : Records M S T) :
    population M ≤ (differenceSet S T).card := by
  let U := (Finset.range 30).filter fun i => M.testBit i
  have hl : U ⊆ (differenceSet S T).image ZMod.val := by
    intro i hi
    obtain ⟨b, hb, a, ha, rfl⟩ := (h i).mp (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨_, mem_differenceSet.mpr ⟨b, hb, a, ha, rfl⟩, rfl⟩
  refine le_trans ?_ ((Finset.card_le_card hl).trans Finset.card_image_le)
  have ht := Finset.sum_le_sum (s := Finset.range 5) (fun i _ => residue (M >>> i) 6)
  simp only [Nat.testBit_shiftRight, show band 6 = 34636833 from rfl] at ht
  rw [grouped (fun i => if M.testBit i then 1 else 0)] at ht
  rw [show U = _ from rfl, Finset.card_filter]
  simpa only [population, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.shiftRight_zero] using ht

end ConductorDescent.ThinProducts
