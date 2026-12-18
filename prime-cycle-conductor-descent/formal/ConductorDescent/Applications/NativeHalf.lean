module

public import ConductorDescent.Applications.NativeEdges
public import ConductorDescent.Applications.NativeOpposite

/-!
# Testing the signed histogram key

Use the bins at digits minus one, one and zero for lags one through nine.
Each contributes three bits. A complementary pair has the forward
bits of either row equal to the opposite bits of the other.
-/

public section

namespace ConductorDescent.Nineteen.Columns

open OddCatalog

/-- Digit bin used by a bit of the key. -/
@[expose]
def bin (j : ℕ) := if j < 27 then 4 else if j < 54 then 1 else 0

/-- Lag used by a bit of the key. -/
@[expose]
def lag (j : ℕ) := 1+(j%27)/3

/-- The forward or opposite version of the histogram projection. -/
@[expose]
def half (b : Bank) (r : Bool) (j : ℕ) : ℕ :=
  let d := bin j
  let f := read b (if r then (5-d)%5 else d) (lag j)
  if !r then f (j%3) else
  if j%3 == 0 then f 0 else
  if j%3 == 1 then if d == 0 then flip (f 1 ^^^ f 0) else f 1 ^^^ f 0
  else if d == 0 then flip (f 2 ^^^ (f 0 &&& f 1)) else f 2 ^^^ (f 0 ||| f 1)

variable {b : Bank} {i i' : ℕ}

theorem front (h : Valid b i) (j : ℕ) :
    (half b false j).testBit i =
      (hist (row b i) (lag j) (bin j)).testBit (j % 3) :=
  read_bit h _ _ (by omega)

private theorem bin_neg (j : ℕ) : (↑((5-bin j)%5) : ZMod 5) = -(bin j : ZMod 5) := by
  unfold bin
  split
  · decide
  split <;> decide

theorem back (h : Valid b i) (j : ℕ) :
    (half b true j).testBit i =
      minusBit (bin j == 0) (hist (row b i) (lag j) (-↑(bin j))).testBit (j % 3) := by
  simp only [half, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
    apply_ite (Nat.testBit · i), flip_bit h.1, Nat.testBit_xor, Nat.testBit_or,
    Nat.testBit_and, read_bit h _ _ (by decide : 0 < 3), read_bit h _ _ (by decide : 1 < 3),
    read_bit h _ _ (by decide : 2 < 3), bin_neg, minusBit]

theorem complement (h : Valid b i) (h' : Valid b i')
    (hp : Paired (row b i) (row b i')) (j : ℕ) :
    (half b false j).testBit i = (half b true j).testBit i' := by
  have ht : (lag j : ZMod 19) ≠ 0 := by
    intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by unfold lag; omega), ZMod.val_zero] at hv
    unfold lag at hv
    omega
  have hd : (bin j : ZMod 5) = 0 ↔ (bin j == 0) = true := by
    unfold bin
    split
    · decide
    split <;> decide
  have he := hp _ ht (bin j)
  rw [hist_neg] at he
  simp only [hd] at he
  rw [front h, back h']
  exact minus_bit (by omega) he

theorem same_half (h : Valid b i) (h' : Valid b i') (he : row b i = row b i')
    (r : Bool) (j : ℕ) : (half b r j).testBit i = (half b r j).testBit i' := by
  cases r
  · rw [front h, front h', he]
  rw [back h, back h', he]

end ConductorDescent.Nineteen.Columns
