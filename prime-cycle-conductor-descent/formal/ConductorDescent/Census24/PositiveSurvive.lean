module

public import ConductorDescent.Census24.PositiveFailures
import ConductorDescent.Census24.PositiveDuplicates

/-!
# Survival of the two chosen masks

The periodic checks read each side at its own index. A sorted
pair satisfying every signed bound therefore has its bit set.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

variable {a b x : ℕ}

private theorem first (ha : a < 462) (hs : Sorted (letters x 0) a) (b : ℕ) :
    (tile (17*462) (duplicates (letters x 0)) 9 463).testBit (17*address a b) = false := by
  have hi := address_lt (b := b) ha
  rw [test_tile (by decide) (duplicates_lt _) (by decide) (by omega),
    Nat.mul_mod_mul_left, address_left _ _ ha, sorted_pass ha hs]

private theorem extra {m n y : ℕ} (hy : y < 2^m) (hm : m < n) :
    y ||| (1 <<< m) < 2^n := by
  rw [Nat.shiftLeft_eq, one_mul]
  have ht := Nat.pow_lt_pow_right (by decide : 1 < 2) hm
  exact Nat.or_lt_two_pow (hy.trans ht) ht

private theorem padding {m n : ℕ} (h : m < n) :
    (1 <<< n).testBit m = false := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_false (by omega)]

private theorem second (ha : a < 462) (hb : b < 462) (hs : Sorted (letters x 1) b) :
    (tile (17*463) (duplicates (letters x 1) ||| (1 <<< (17*462))) 9 462).testBit
      (17*address a b) = false := by
  have hi := address_lt (b := b) ha
  rw [test_tile (by decide) (extra (duplicates_lt _) (by decide)) (by decide) (by omega),
    Nat.mul_mod_mul_left,
    address_right _ _ (by omega), Nat.testBit_or, sorted_pass hb hs,
    padding (by omega), Bool.or_false]

private theorem all_bits {α : Type} (l : List α) (f : α → ℕ) (i : ℕ)
    (h : ∀ z ∈ l, (f z).testBit i = false) :
    (l.foldr (fun z bad => f z ||| bad) 0).testBit i = false := by
  induction l with
  | nil => exact Nat.zero_testBit _
  | cons z l ih =>
    rw [List.foldr_cons, Nat.testBit_or, h z List.mem_cons_self,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), Bool.or_false]

theorem admissible_of (hg : Parity.Good (Parity.read x))
    (ha : a < 462) (hb : b < 462)
    (hs : Sorted (letters x 0) a) (ht : Sorted (letters x 1) b)
    (hv : ∀ z ∈ directions, |score (sequence (letters x 0) real z) a| +
      |score (sequence (letters x 1) imag z) b| ≤ 11384) :
    admissible x a b = true := by
  have hi := address_lt (b := b) ha
  have hu : (units 213906).testBit (17*address a b) = true := by
    rw [units_eq, test_pack (by decide) (by intros; decide) (by omega), Nat.mul_mod_right]
    rfl
  have he (p : ℕ × ℕ) (hp : p ∈ tables) :
      (fails (letters x 0) (letters x 1) p).testBit (17*address a b+16) = false := by
    rw [tables_eq, List.mem_map] at hp
    obtain ⟨z,hz,rfl⟩ := hp
    exact passes hg z ha hb (hv z hz)
  simp only [admissible, allowed, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
    Nat.testBit_shiftRight, hu, first ha hs b, second ha hb ht, Nat.add_comm 16, all_bits _ _ _ he]
  rfl

end ConductorDescent.Pentagon.Positive
