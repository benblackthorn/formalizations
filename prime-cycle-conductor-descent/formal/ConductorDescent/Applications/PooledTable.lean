module

public import Mathlib.Data.Nat.Basic

/-!
# Two lists of six slots

Set aside the marked slot in each row. Each occupied nonzero class
up to sign uses at least two of the ten remaining slots. A column
chooses the row totals for that class and then the positive counts
within both totals. Unused slots return to the two marked labels.

Each bit of a mask indexes one allocation. The same recursion and
order are used for every location, recording presence and uniqueness.
-/

public section

namespace ConductorDescent.Pooled

/-- Append a range of allocations. -/
@[expose]
def join (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 ||| b.2.1 <<< a.1, a.2.2 ||| b.2.2 <<< a.1)

/-- Concatenation in increasing order. -/
@[expose]
def sections (f : ℕ → ℕ × ℕ × ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | n + 1 => join (sections f n) (f n)

/-- A range of constant multiplicity. -/
@[expose]
def uniform (w n : ℕ) : ℕ × ℕ × ℕ :=
  (w, if n = 0 then 0 else 2 ^ w - 1, if n = 1 then 2 ^ w - 1 else 0)

/-- Read one of the four counts for a nonzero class. -/
@[expose]
def entry (j x y s t : ℕ) : ℕ :=
  if j = 0 then s else if j = 1 then x - s else if j = 2 then t else y - t

/-- Evaluate the argument at a small numeral to share the recurrent subproblems. -/
@[expose]
def small (f : ℕ → ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  match i with
  | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 3 | 4 => f 4 | 5 => f 5 | _ => f i

/-- List the choices for k columns when a and b slots remain.
The four locations per column come before the two marks. -/
@[expose]
def table : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, a, b, j => uniform 1 (if j = 0 then a + 1 else b + 1)
  | k + 1, a, b, j => sections (fun x => sections (fun y =>
    if 2 ≤ x + y ∧ 2 * k + x + y ≤ a + b then
      let C := small (fun m => small (fun n => table k m n (j - 4)) (b - y)) (a - x)
      if j < 4 then sections (fun s => sections (fun t =>
        uniform C.1 (entry j x y s t)) (y + 1)) (x + 1)
      else sections (fun _ => C) ((x + 1) * (y + 1))
    else (0, 0, 0)) (b + 1)) (a + 1)

/-- Use a shared table for each of the at most twenty-two locations. -/
@[expose]
def lookup (k j : ℕ) : ℕ × ℕ × ℕ :=
  small (fun n =>
    let f := table n 5 5
    match j with
    | 0 => f 0 | 1 => f 1 | 2 => f 2 | 3 => f 3 | 4 => f 4 | 5 => f 5
    | 6 => f 6 | 7 => f 7 | 8 => f 8 | 9 => f 9 | 10 => f 10 | 11 => f 11
    | 12 => f 12 | 13 => f 13 | 14 => f 14 | 15 => f 15 | 16 => f 16 | 17 => f 17
    | 18 => f 18 | 19 => f 19 | 20 => f 20 | 21 => f 21 | _ => f j) k

end ConductorDescent.Pooled
