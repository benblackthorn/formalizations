module

public import ConductorDescent.Census24.PositiveResidues

/-!
# The tally counts the positions tested

The final mask keeps only bit zero of each field. Its field
values are therefore the indicators of the retained positions.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

open Binary

private theorem low {n x : ℕ} (h : x ≤ 1) (hn : n ≠ 0) :
    x.testBit n = false := by
  apply Nat.testBit_lt_two_pow
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (by omega : 0 < n))

private theorem sparse (n z : ℕ) :
    let x := units n ^^^ (units n &&& z)
    x = pack 17 (fun i => if x.testBit (17*i) then 1 else 0) n := by
  intro x
  let f := fun i => if x.testBit (17*i) then 1 else 0
  have hf (i : ℕ) : f i ≤ 1 := by unfold f; split <;> decide
  have hs (i : ℕ) (_ : i < n) : f i < 2^17 := (hf i).trans_lt (by decide)
  have hu : units n < 2^(n*17) := by
    rw [units_eq]
    exact pack_lt (by decide) (fun _ _ => by decide)
  change x = pack 17 f n
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < n*17
  · rw [test_pack (by decide) hs h]
    by_cases hm : i%17 = 0
    · rw [hm, Nat.testBit_zero]
      unfold f
      rw [show 17*(i/17) = i by omega]
      cases x.testBit i <;> decide
    have he : (units n).testBit i = false := by
      rw [units_eq, test_pack (by decide) (fun _ _ => by decide) h]
      exact low (by decide) hm
    rw [low (hf _) hm]
    simp only [x, Nat.testBit_xor, Nat.testBit_and, he, Bool.false_and]
    decide
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt h)
  have hx : x < 2^(n*17) := Nat.xor_lt_two_pow hu (Nat.and_le_left.trans_lt hu)
  rw [Nat.testBit_lt_two_pow (hx.trans_le hw),
    Nat.testBit_lt_two_pow ((pack_lt (by decide) hs).trans_le hw)]

theorem cost_eq (x : ℕ) :
    cost x = ((range 213906).filter fun i => (allowed x).testBit (17*i)).card := by
  rw [card_filter, cost]
  let f := fun i => if (allowed x).testBit (17*i) then 1 else 0
  have h : allowed x = pack 17 f 213906 := by
    unfold f allowed
    exact sparse _ _
  exact (congrArg tally h).trans (tally_pack (by intro i; unfold f; split <;> decide))

end ConductorDescent.Pentagon.Positive
