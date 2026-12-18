module

public import ConductorDescent.NineMotion.Capacity.Columns
public import ConductorDescent.Applications.PlaneBasics

/-!
# Exact column populations

Compress the list once for each binary digit. A row matches
a prescribed count if no tested digit disagrees with it.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open Pentagon.Binary Plane

/-- Column j of the population. -/
@[expose]
def binary : List ℕ → ℕ → ℕ
  | xs, 0 => (compress xs).1
  | xs, j+1 => binary (compress xs).2 j

/-- The first w rows outside a given set. -/
@[expose]
def outside (w x : ℕ) : ℕ := (2 ^ w - 1) &&& ((2 ^ w - 1) ^^^ x)

/-- Compare the first d bits of a population with n. -/
@[expose]
def exactly (w : ℕ) (xs : List ℕ) (d n : ℕ) : ℕ :=
  outside w (anyBit (fun j => if n.testBit j then (2 ^ w - 1) ^^^ binary xs j
    else binary xs j) d)

variable {i j n w x d : ℕ} {xs : List ℕ}

theorem binary_bit (xs : List ℕ) (i j : ℕ) :
    (binary xs j).testBit i = (tally i xs).testBit j := by
  induction j generalizing xs with
  | zero =>
    rw [binary, Nat.testBit_zero (tally i xs), ← tally_compress i xs, Nat.add_mul_mod_self_left]
    cases (compress xs).1.testBit i <;> rfl
  | succ j ih =>
    rw [binary, ih, Nat.testBit_succ]
    have hh := tally_compress i xs
    have ht : digit ((compress xs).1.testBit i) ≤ 1 := by
      unfold Pentagon.Binary.digit
      split <;> decide
    rw [show tally i xs / 2 = tally i (compress xs).2 by omega]

theorem outside_bit : (outside w x).testBit i = true ↔ i < w ∧ ¬ x.testBit i = true := by
  rw [outside, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right fun hi => ?_
  rw [decide_eq_true hi]
  cases x.testBit i <;> decide

theorem exactly_bit (hs : tally i xs < 2 ^ d) (hn : n < 2 ^ d) :
    (exactly w xs d n).testBit i = true ↔ i < w ∧ tally i xs = n := by
  rw [exactly, outside_bit, anyBit_iff]
  refine and_congr_right fun hi => ?_
  have he (j : ℕ) :
      (if n.testBit j then (2 ^ w - 1) ^^^ binary xs j else binary xs j).testBit i = true ↔
        (tally i xs).testBit j ≠ n.testBit j := by
    cases h : n.testBit j <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi, binary_bit] <;>
      cases (tally i xs).testBit j <;> decide
  simp only [he]
  constructor
  · intro hx
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < d
    · exact by_contradiction fun hh => hx ⟨j, hj, hh⟩
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ j by omega)
    rw [Nat.testBit_lt_two_pow (hs.trans_le hl), Nat.testBit_lt_two_pow (hn.trans_le hl)]
  rintro h ⟨j, _, he⟩
  exact he (by rw [h])

end ConductorDescent.NineMotion.Unequal
