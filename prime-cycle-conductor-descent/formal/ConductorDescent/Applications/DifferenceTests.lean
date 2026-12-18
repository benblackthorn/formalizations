module

public import Mathlib.Data.Nat.Basic

/-!
# Directed differences with a common triple

Both sets contain 0, 1 and z. Write the first set as these three
points together with x < y, and the second with either u alone or
v < u. Store each column of the difference table by its bits. Prune
a prefix once it uses more than ten residues.

The five integer masks in `within` are checked against their affine
maps in the proof of `span_of_within`. All finite evaluations are
ordinary kernel computations.
-/

public section

namespace ConductorDescent.DifferenceTests

/-- Check a population bound by clearing one set bit at a time. -/
@[expose]
def atMost : ℕ → ℕ → Bool
  | 0, n => n == 0
  | k + 1, n => atMost k (n &&& (n - 1))

/-- The five differences with one specified lower site. -/
@[expose]
def column (z x y v : ℕ) : ℕ :=
  2 ^ ((29 - v) % 29) ||| 2 ^ ((30 - v) % 29) ||| 2 ^ ((z + 29 - v) % 29) |||
    2 ^ ((x + 29 - v) % 29) ||| 2 ^ ((y + 29 - v) % 29)

/-- The union of the columns for the shared triple. -/
@[expose]
def corners (z x y : ℕ) : ℕ :=
  column z x y 0 ||| column z x y 1 ||| column z x y z

/-- Test containment in one of five fixed affine intervals. -/
@[expose]
def within (M : ℕ) : Bool :=
  M &&& 532676863 == M || M &&& 470284303 == M || M &&& 528482815 == M ||
    M &&& 534773887 == M || M &&& 406724359 == M

/-- Check a predicate on all natural numbers below a given bound. -/
@[expose]
def below (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => p k && below p k

/-- Test membership in the shared triple. -/
@[expose]
def used (z v : ℕ) : Bool := v == 0 || v == 1 || v == z

/-- Test the four-site branch and every possible fifth site. -/
@[expose]
def lastTwo (z x y u : ℕ) : Bool :=
  let M := corners z x y ||| column z x y u
  (!atMost 9 M || within M) &&
    (!atMost 10 M || below (fun v =>
      let N := M ||| column z x y v
      used z v || !atMost 10 N || within N) u)

/-- Check all lower masks for this upper mask. -/
@[expose]
def lowerRow (z x y : ℕ) : Bool :=
  !atMost 10 (corners z x y) ||
    below (fun u => used z u || lastTwo z x y u) 29

/-- Check all upper masks for a fixed triple. -/
@[expose]
def tripleTest (z : ℕ) : Bool :=
  below (fun y => used z y || below (fun x => used z x || lowerRow z x y) y) 29

/-- Exhaust the upper and lower rows for the five normalized triples. -/
theorem checked {z : ℕ} (h : z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 9) :
    tripleTest z = true := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

end ConductorDescent.DifferenceTests
