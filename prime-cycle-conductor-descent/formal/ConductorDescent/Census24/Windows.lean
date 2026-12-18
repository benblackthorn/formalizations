module

public import ConductorDescent.Basic.BitFields
public import ConductorDescent.Census24.LaneOrder

/-!
# Reading a sorted window of signatures

Within each signature class the side and low multiplicities break
ties in the order. Equal signatures on adjacent rows are allowed
only for the same side. Both assertions pass to every subinterval.
-/

public section

namespace ConductorDescent.Census24

open Finset
open scoped Classical

namespace Windows

open DigitCheck (mask)

open Nineteen.SignedKeys renaming value → number

open OddCatalog (rank rank_bound rank_high small small_eq)

/-- Width used for bitwise complements. -/
@[expose]
def capacity (r : ℕ) : ℕ := if r == 6 then 262144 else 131072

/-- Complement on the chosen window. -/
@[expose]
def flip (r a : ℕ) := Nat.xor (mask (capacity r)) a

/-- Check that all requested bits are present. -/
@[expose]
def contains (x y : ℕ) : Bool := Nat.beq (Nat.land x y) y

/-- Low n bits, one side bit, then the signature. -/
@[expose]
def combined (low sig : ℕ → ℕ) (n side j : ℕ) :=
  if j < n then low j else if j == n then side else sig (j-(n+1))

/-- Strict order on the full key and no change of side on a tie. -/
@[expose]
def ordered (r : ℕ) (low sig : ℕ → ℕ) (n m side : ℕ) :=
  rising (combined low sig n side) (n+1+m) &&&
    (differing sig m ||| flip r (side ^^^ (side >>> 1)))

/-- Relations between two positions in this order. -/
structure Before (low sig : ℕ → ℕ) (n m side i j : ℕ) : Prop where
  strict : number (combined low sig n side) (n+1+m) i <
    number (combined low sig n side) (n+1+m) j
  weak : number sig m i ≤ number sig m j
  same : number sig m i = number sig m j → side.testBit i = side.testBit j

variable {r n m i j k a b side : ℕ} {low sig : ℕ → ℕ}

theorem flip_bit (hi : i < capacity r) : (flip r a).testBit i = !(a.testBit i) := by
  rw [flip, mask, Nat.xor_eq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases a.testBit i <;> rfl

theorem contains_bit (h : contains a b = true) (hi : b.testBit i = true) :
    a.testBit i = true := by
  rw [contains, Nat.beq_eq, Nat.land_eq] at h
  have ht := congrArg (fun x => Nat.testBit x i) h
  simpa only [Nat.testBit_and, hi, Bool.and_true] using ht

theorem Before.trans (h : Before low sig n m side i j) (k' : Before low sig n m side j k) :
    Before low sig n m side i k := by
  refine ⟨h.strict.trans k'.strict,h.weak.trans k'.weak,?_⟩
  intro he
  exact (h.same (le_antisymm h.weak (k'.weak.trans_eq he.symm))).trans
    (k'.same (le_antisymm k'.weak (he.ge.trans h.weak)))

theorem ordered_bit (hi : i < capacity r) (ho : (ordered r low sig n m side).testBit i = true) :
    Before low sig n m side i (i+1) := by
  rw [ordered, Nat.testBit_and, Bool.and_eq_true, rising_bit, Nat.testBit_or, Bool.or_eq_true,
    flip_bit hi, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.add_comm 1] at ho
  refine ⟨ho.1,?_,?_⟩
  · have e := rank_high (n := n+1) (m := m) ho.1.le
    have he (t : ℕ) : combined low sig n side (n+1+t) = sig t := by
      simp [combined, show ¬n+1+t < n by omega, show n+1+t ≠ n by omega]
    simpa only [number, he] using e
  intro e
  rcases ho.2 with hd | ht
  · exact (differing_ne hd e).elim
  cases ha : side.testBit i <;> cases hb : side.testBit (i+1) <;> simp_all only [Bool.not_true,
    Bool.false_eq_true, Bool.false_xor, Bool.true_xor, Bool.not_false]

theorem Before.different (h : Before low sig n m side i j) (hs : side.testBit i = side.testBit j)
    (he : number low n i = number low n j) : number sig m i ≠ number sig m j := by
  intro hk
  apply h.strict.ne
  apply eq_number
  intro u hu
  by_cases h₁ : u < n
  · rw [combined, ite_eq_left h₁, eq_bits he h₁]
  by_cases h₂ : u = n
  · subst u
    simpa only [combined, lt_self_iff_false, ite_false, beq_self_eq_true, ite_true] using hs
  rw [combined, ite_eq_right h₁, ite_eq_right (by simpa using h₂), eq_bits hk (by omega)]

end Windows

end ConductorDescent.Census24
