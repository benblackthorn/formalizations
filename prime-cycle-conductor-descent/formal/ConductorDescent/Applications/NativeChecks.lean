module

public import ConductorDescent.Applications.NativeKeys

/-!
# Parallel tests of adjacent keys

Check strict increase of the full key and exclude a change of sign
where the minimum stays constant. A separate bit test excludes a tie
between the two versions of a row.
-/

public section

namespace ConductorDescent.Nineteen.SignedKeys

open OddCatalog

/-- Move the next row to the current position in every column. -/
@[expose]
def nextRow (f : ℕ → ℕ) := fun j => f j >>> 1

/-- Test the two conditions on adjacent rows. -/
@[expose]
def checks (r f g : ℕ → ℕ) (k n w : ℕ) : Bool :=
  let adj := (2^w-1) >>> 1
  let s := gt f g n
  ((gt (nextRow (tag r f g k n)) (tag r f g k n) (k+1+n) &&& adj) == adj) &&
  (((s ^^^ (s >>> 1)) &&& adj &&& flip (gt (nextRow (canon f g n)) (canon f g n) n)) == 0)

/-- Reject equal forward and opposite keys. -/
@[expose]
def untied (f g : ℕ → ℕ) (n w : ℕ) : Bool :=
  let m := 2^w-1
  ((gt f g n ||| gt g f n) &&& m) == m

/-- Strictly sorted, with a single sign in each group of equal minima. -/
@[expose]
def Ordered (r f g : ℕ → ℕ) (k n w : ℕ) : Prop :=
  (∀ i, i+1 < w → stamp r f g k n i < stamp r f g k n (i+1)) ∧
  (∀ i, i+1 < w → value (canon f g n) n i = value (canon f g n) n (i+1) →
    (gt f g n).testBit i = (gt f g n).testBit (i+1))

variable {r f g : ℕ → ℕ} {i n k w : ℕ}

theorem tested {a m : ℕ} (he : a &&& m = m) (hi : m.testBit i = true) :
    a.testBit i = true := by
  have ht := congrArg (fun x : ℕ => x.testBit i) he
  simpa only [Nat.testBit_and, hi, Bool.and_true] using ht

theorem mask_bit (hi : i < w) : Nat.testBit (2 ^ w - 1) i = true := by
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true hi]

theorem next_gt (hi : i < width) :
    (gt (nextRow f) f n).testBit i = true ↔ value f n i < value f n (i+1) := by
  rw [polarity hi]
  simp only [value, nextRow, Nat.testBit_shiftRight, Nat.add_comm 1 i]

theorem ordered_of_checks (hw : w ≤ width) (hc : checks r f g k n w = true) :
    Ordered r f g k n w := by
  simp only [checks, Bool.and_eq_true, beq_iff_eq] at hc
  have hm (i : ℕ) (hi : i+1 < w) : Nat.testBit ((2^w-1) >>> 1) i = true := by
    rw [Nat.testBit_shiftRight, Nat.add_comm 1 i, mask_bit hi]
  constructor
  · intro i hi
    exact (next_gt (by omega : i < width)).mp (tested hc.1 (hm i hi))
  intro i hi he
  have hh : i < width := by omega
  have h := congrArg (fun x : ℕ => x.testBit i) hc.2
  have hn : (gt (nextRow (canon f g n)) (canon f g n) n).testBit i = false := by
    exact Bool.eq_false_iff.mpr fun ht => ((next_gt hh).mp ht).ne he
  simp only [Nat.testBit_and, Nat.testBit_xor, flip_bit hh, hn, hm i hi, Bool.not_false,
    Bool.and_true, Nat.testBit_shiftRight, Nat.add_comm 1 i, Nat.zero_testBit] at h
  exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ h

theorem untied_ne (hw : w ≤ width) (hc : untied f g n w = true) (hi : i < w) :
    value f n i ≠ value g n i := by
  have ht := tested (beq_iff_eq.mp hc) (mask_bit hi)
  rw [Nat.testBit_or, Bool.or_eq_true, polarity (hi.trans_le hw), polarity (hi.trans_le hw)] at ht
  exact ht.elim (fun h => h.ne') (fun h => h.ne)

end ConductorDescent.Nineteen.SignedKeys
