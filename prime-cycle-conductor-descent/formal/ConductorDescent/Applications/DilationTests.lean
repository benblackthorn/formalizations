module

public import ConductorDescent.Applications.DifferenceTests

/-!
# Tests for lifting a small set of signed residues

Multiply the residues by a nonzero scalar, reduce to the centered
interval and add the two possible signs. Equal pair sums modulo q
must have equal integer representatives. A common interval of width
less than half the modulus suffices. Otherwise we compare the set of
integer sums with its translate by one modulus.
-/

public section

namespace ConductorDescent.Dilation

open DifferenceTests

/-- Absolute centered residue. -/
@[expose]
def size (q i : ℕ) : ℕ := min (i % q) (q - i % q)

/-- Bit d records the strict quarter-arc condition for the power d. -/
@[expose]
def short (q i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => short q i k ||| if 4 * size q ((k + 1) * i) < q then 2 ^ (k + 1) else 0

/-- Multipliers satisfying the shortness test on all four residues. -/
@[expose]
def first (q a b c : ℕ) : ℕ :=
  let n := (q - 1) / 4
  short q 1 n &&& short q a n &&& short q b n &&& short q c n

/-- Add the two signed values with a bias of q to a mask. -/
@[expose]
def shifted (q i M : ℕ) : ℕ := (M <<< (q - i)) ||| (M <<< (q + i))

/-- Add all the signed values and zero to a mask. -/
@[expose]
def step (q a b c d M : ℕ) : ℕ :=
  (M <<< q) ||| shifted q a M ||| shifted q b M ||| shifted q c M ||| shifted q d M

/-- Two steps from the singleton zero give all sums, biased by 2q. -/
@[expose]
def sums (q a b c d : ℕ) : ℕ :=
  let f := step q (size q d) (size q (d * a)) (size q (d * b)) (size q (d * c))
  f (f 1)

/-- Look for a dilation whose sum set avoids its translate. -/
@[expose]
def search (q a b c : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => let M := sums q a b c (n + 1)
             (M &&& (M <<< q) == 0) || search q a b c n

/-- A complete domain for four signed labels with the first fixed at one.
Repeated choices allow fewer classes. -/
@[expose]
def check (q lo hi : ℕ) : Bool :=
  below (fun c => decide (c < lo) || below (fun b => below (fun a =>
    decide (a = 0) || first q a b c != 0 || search q a b c (q / 2)) (b + 1)) (c + 1)) hi

end ConductorDescent.Dilation
