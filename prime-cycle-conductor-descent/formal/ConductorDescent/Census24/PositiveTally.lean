module

public import ConductorDescent.Census24.PositivePanel

/-!
# Packing a receipt for a retained parity array

The compact list of positions has one bit per mask pair. Spread
the bits to their original places to verify it. To count the
survivors, add the even and odd fields separately modulo the
square of the base minus one.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

/-- Select the indices in the first 2^22 places whose bit `k` is set. -/
@[expose]
def high (k : ℕ) :=
  tile (2*2^k) (((1 <<< (2^k))-1) <<< (2^k)) (21-k) (2^(21-k))

/-- Spread positions to spacing seventeen, processing index bits from high to low. -/
@[expose]
def expand : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x =>
    let u := x &&& high k
    expand k ((x ^^^ u) ||| (u <<< (16*2^k)))

/-- Count the selected fields in the two residue classes of indices. -/
@[expose]
def tally (x : ℕ) :=
  let z := x%17179869183
  (z &&& 131071) + (z >>> 17)

/-- Number of surviving choices. -/
@[expose]
noncomputable def cost (x : ℕ) := tally (allowed x)

/-- Check the complete position list and a bound for its size. -/
@[expose]
noncomputable def receipt (x dense n : ℕ) : Bool :=
  expand 18 dense == allowed x && decide (cost x ≤ n)

end ConductorDescent.Pentagon.Positive
