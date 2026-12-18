module

import ConductorDescent.Census24.PositiveWeights
public import ConductorDescent.Census24.PositiveChosen

/-!
# Handling repeated letters

A mask sorted within each run of equal letters never sets
a duplicate flag. The flag integer fits into a single period.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

open Binary

variable {a s : ℕ} {xs : List ℕ}

private theorem pattern_lt (s : ℕ) : pattern s < 2^(17*462) := by
  rw [Nat.mul_comm 17 462]
  exact pack_lt (by decide) fun a _ => by split <;> decide

private theorem pattern_test (ha : a < 462) (s : ℕ) :
    (pattern s).testBit (17*a) = pick a s := by
  rw [pattern, test_pack (by decide) (by intros; split <;> decide) (by omega),
    Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right]
  cases pick a s <;> decide

private theorem other_test (ha : a < 462) (s : ℕ) :
    (units 462 - pattern s).testBit (17*a) = !pick a s := by
  rw [pattern_complement, test_pack (by decide) (by intros; split <;> decide) (by omega),
    Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right]
  cases pick a s <;> decide

private theorem duplicates_bound (xs : List ℕ) {n : ℕ}
    (hp : ∀ s, pattern s < 2^n) : duplicates xs < 2^n := by
  unfold duplicates
  generalize hh : List.range 11 = ss
  have h (i : ℕ) (hi : i ∈ ss) : i < 11 := List.mem_range.mp (hh.symm ▸ hi)
  clear hh
  induction ss with
  | nil =>
    exact Nat.two_pow_pos n
  | cons i ss ih =>
    have hi := h i List.mem_cons_self
    specialize ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.foldr_cons]
    split
    · rw [pattern_at (by omega)]
      exact Nat.or_lt_two_pow (Nat.and_le_left.trans_lt (hp i)) ih
    exact ih

theorem duplicates_lt (xs : List ℕ) : duplicates xs < 2^(17*462) :=
  duplicates_bound xs pattern_lt

theorem sorted_pass (ha : a < 462) (hs : Sorted xs a) :
    (duplicates xs).testBit (17*a) = false := by
  unfold duplicates
  generalize hh : List.range 11 = ss
  have h (i : ℕ) (hi : i ∈ ss) : i < 11 := List.mem_range.mp (hh.symm ▸ hi)
  clear hh
  induction ss with
  | nil => exact Nat.zero_testBit _
  | cons i ss ih =>
    have hi := h i List.mem_cons_self
    specialize ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [List.foldr_cons]
    split
    next he =>
      rw [Nat.testBit_or, ih, Bool.or_false, Nat.testBit_and, pattern_at (by omega),
        pattern_at (by omega), pattern_test ha, other_test ha]
      cases he' : pick a i
      · rfl
      rw [hs i hi (beq_iff_eq.mp he) he']
      rfl
    exact ih

end ConductorDescent.Pentagon.Positive
