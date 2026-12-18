module

public import Mathlib.Tactic.Eval

/-!
# Columns of natural-number certificates

Each field is written in base 2⁴⁰⁹⁶ with its low digits first.
All shifts in a read operate inside one field. The split is
only for constructing witnesses. Their contents are checked
by the subsequent proofs.
-/

public section

namespace ConductorDescent.ColumnBank

/-- Write the first `n` columns of width `w` in small digits. -/
@[expose]
def split (w n x : Nat) : List (List Nat) :=
  (List.range n).map fun i =>
    let m := x >>> (w * i) &&& (2 ^ w - 1)
    (List.range ((w + 4095) / 4096)).map fun j =>
      m >>> (4096 * j) &&& (2 ^ 4096 - 1)

/-- Decode the digits of one column. -/
@[expose]
def read : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| (read xs <<< 4096)

/-- Look up a column, with zero as the default. -/
@[expose]
def column (bank : List (List Nat)) (i : Nat) : Nat := read (bank.getD i [])

end ConductorDescent.ColumnBank
