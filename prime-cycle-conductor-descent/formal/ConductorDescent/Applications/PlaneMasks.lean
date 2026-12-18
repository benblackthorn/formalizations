module

public import Mathlib.Data.Nat.Basic

/-!
# Simultaneous tests on four decimal digits

A bit position from zero through 9999 specifies four choices.
The same positions can be used for allocating the eight slots,
or for choosing four pairs of signed residues.
-/

public section

namespace ConductorDescent.Plane

/-- Union of finitely many bit sets. -/
@[expose]
def anyBit (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => anyBit f n ||| f n

/-- Repeat a block of width n in ten adjacent positions. -/
@[expose]
def copies (n m : ℕ) : ℕ := anyBit (fun i => m <<< (n * i)) 10

/-- All four-digit strings, allowing initial zeros. -/
@[expose]
def all : ℕ := 2 ^ 10000 - 1

/-- Projection to digit k, counting from the right. -/
@[expose]
def digit (t k : ℕ) : ℕ := t / 10 ^ k % 10

/-- Lift a predicate on one digit to the joint bit set. -/
@[expose]
def plane (k : ℕ) (p : ℕ → Bool) : ℕ :=
  let n := 10 ^ k
  let v := anyBit (fun i => if p i then (2 ^ n - 1) <<< (n * i) else 0) 10
  if k = 0 then copies 1000 (copies 100 (copies 10 v))
  else if k = 1 then copies 1000 (copies 100 v)
  else if k = 2 then copies 1000 v else v

/-- Select four decimal choices encoded as a single natural number. -/
@[expose]
def pack (f : ℕ → ℕ) : ℕ := f 0 + 10 * f 1 + 100 * f 2 + 1000 * f 3

/-- Rejection tests use set intersection with the relative complement. -/
@[expose]
def omitBits (x y : ℕ) : ℕ := x &&& (all ^^^ y)

/-- Visit only the positions set in a sparse mask. -/
@[expose]
def scan (p : ℕ → Bool) (a m : ℕ) : ℕ → Bool
  | 0 => m &&& 1 == 0 || p a
  | n + 1 =>
    m == 0 ||
      (scan p a (m &&& (2 ^ (2 ^ n) - 1)) n && scan p (a + 2 ^ n) (m >>> (2 ^ n)) n)

end ConductorDescent.Plane
