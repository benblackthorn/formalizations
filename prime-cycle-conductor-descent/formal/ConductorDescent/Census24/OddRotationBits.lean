module

public import ConductorDescent.Census24.OddPalettes

/-!
# Testing all differences from one label at once

A q-bit mask stores the value of a binary function at each
residue. A rotation gives its value on the differences from a
specified residue to all others.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q k a : ℕ}

/-- The bit mask of a list of integers. -/
@[expose]
def positions : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^x ||| positions xs

/-- For a and b below q, bit b is the old bit at b minus a modulo q. -/
@[expose]
def rotate (q k a : ℕ) :=
  ((k &&& (2^q-1)) ||| (k <<< q)) >>> (q-a)

/-- Compare every translated mask with the original on the list. -/
@[expose]
def respectsSet (q k : ℕ) (as : List ℕ) : Bool :=
  let mask := positions as
  as.all fun a => Nat.beq ((rotate q k a ^^^ k) &&& mask) (if k.testBit a then mask else 0)

theorem positions_bit {as : List ℕ} :
    (positions as).testBit a = true ↔ a ∈ as := by
  induction as with
  | nil => simp [positions]
  | cons b bs ih =>
    rw [positions, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih,
      List.mem_cons, eq_comm (a := b)]

theorem diff_val [NeZero q] (a b : ZMod q) :
    (rotate q k b.val).testBit a.val = k.testBit (a-b).val := by
  have hb := ZMod.val_lt b
  rw [rotate, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft]
  by_cases h : b.val ≤ a.val
  · rw [decide_eq_false (by omega : ¬ q-b.val+a.val < q),
      decide_eq_true (by omega : q ≤ q-b.val+a.val), Bool.and_false, Bool.false_or,
      Bool.true_and, ZMod.val_sub h, show q-b.val+a.val-q = a.val-b.val by omega]
  have : NeZero (b-a) :=
    ⟨sub_ne_zero.mpr fun he => h (le_of_eq (congrArg ZMod.val he))⟩
  rw [decide_eq_true (by omega : q-b.val+a.val < q),
    decide_eq_false (by omega : ¬ q ≤ q-b.val+a.val), Bool.and_true, Bool.false_and,
    Bool.or_false, ← neg_sub b a, ZMod.val_neg_of_ne_zero, ZMod.val_sub (le_of_not_ge h),
    show q-b.val+a.val = q-(b.val-a.val) by omega]

theorem respects_bit [NeZero q] {as : List ℕ} (h : respectsSet q k as = true)
    {a b : ZMod q} (ha : a.val ∈ as) (hb : b.val ∈ as) :
    k.testBit (a-b).val = (k.testBit a.val ^^ k.testBit b.val) := by
  have e := Nat.beq_eq.mp (List.all_eq_true.mp h _ hb)
  have ht := congrArg (fun n : ℕ => n.testBit a.val) e
  simp only [Nat.testBit_and, Nat.testBit_xor, diff_val, positions_bit.mpr ha,
    Bool.and_true] at ht
  cases h₁ : k.testBit a.val <;> cases h₂ : k.testBit b.val <;>
    cases h₃ : k.testBit (a-b).val <;>
    simp [h₁,h₂,h₃,positions_bit.mpr ha] at ht ⊢

end ConductorDescent.Census24.OddLabels
