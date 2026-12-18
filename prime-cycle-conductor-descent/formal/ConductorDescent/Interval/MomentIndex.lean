module

public import ConductorDescent.Interval.MomentWords

/-!
# A checked table indexed by a first moment

The stored value is one plus the logarithm of the second
moment. Zero denotes absence. Each use checks the proposed
table on all the candidate entries.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits Triad

/-- A proposed table for looking up second moments. -/
@[expose]
def index (xs : List Data) : ℕ :=
  xs.foldl (fun t x => t ||| ((x.2.val + 1) <<< (10 * x.1.val))) 0

/-- A slot is occupied. -/
@[expose]
def present (t : ℕ) (x : K) : Bool := decide (0 < get t x.val)

/-- Read one slot. Empty slots are ignored by the tests. -/
@[expose]
def lookup (t : ℕ) (x : K) : K :=
  ⟨(get t x.val - 1) % 729, Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))⟩

end ConductorDescent.Interval.Moment
