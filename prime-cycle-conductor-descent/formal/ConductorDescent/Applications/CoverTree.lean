module

public import ConductorDescent.Applications.CoverReader

/-!
# Completing the common triple

Extend the lower mask in decreasing order. Prune a branch
whose current differences already exceed the final bound.
For a finished lower mask check both that mask itself and
every allowed subset of the complement of its differences.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

/-- Count each bit at most once. The five summands select positions
in separate residue classes modulo five. -/
@[expose]
def population (M : ℕ) : ℕ :=
  ((M &&& 34636833) % 31) + (((M >>> 1) &&& 34636833) % 31) +
  (((M >>> 2) &&& 34636833) % 31) + (((M >>> 3) &&& 34636833) % 31) +
  (((M >>> 4) &&& 34636833) % 31)

/-- Add the remaining sites below the specified limit. The masks B
and M record the lower sites and the differences seen so far. -/
@[expose]
def extend (z x y m : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, B, M => rejects z x y m B && large z x y (24 - m) (536870911 ^^^ M)
  | k + 1, lim, B, M =>
      below (fun i =>
        let N := M ||| column z x y i
        decide (i < k + 2) || used z i || decide (5 + m < population N) ||
          extend z x y m k i (B ||| 2 ^ i) N) lim

/-- Start the search at the common triple. -/
@[expose]
def start (z x y m : ℕ) : Bool :=
  decide (5 + m < population (corners z x y)) ||
    extend z x y m (m - 3) 29 (3 ||| 2 ^ z) (corners z x y)

/-- Test a range of larger upper sites for the fixed triple. -/
@[expose]
def rows (z m a w : ℕ) : Bool :=
  below (fun j =>
    let y := a + j
    used z y || below (fun x => used z x || start z x y m) y) w

end ConductorDescent.ThinProducts
