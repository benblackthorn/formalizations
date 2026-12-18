module

public import ConductorDescent.Applications.PentagonColouring

/-!
# A counting formula for one time column

When the half-turn test applies, opposite colours have equal
projected counts within each child at two and four columns.
At eight columns they are exchanged between the children.
A single weighted condition suffices for the upper bound,
using only the column size when the test is off.
-/

public section

namespace ConductorDescent.Pentagon.Count

open Grid


variable (s : Stage)

/-- The low digit records a mass between zero and twice the prescribed mass. -/
@[expose]
def radix := 2*(12/s.k)+1

/-- The weights applied to the five colours. -/
@[expose]
def colour (a : ℕ) :=
  if s.turn then
    if s.k = 4 then
      if a = 0 then 2*radix s else if a = 1 ∨ a = 4 then 1 else 0
    else
      let n := 12/s.k
      if a = 0 then n+1 else if a = 1 then n+2 else if a = 2 then 2*(n+1)
      else if a = 3 then 0 else n
  else 0

/-- Weight of a full digit. -/
@[expose]
def weight (d : ℕ) := 1 + radix s * colour s (d%5)

/-- Required weighted sum of the projected counts. -/
@[expose]
def goal (r j : ℕ) :=
  if s.turn then
    if s.k = 4 then
      radix s * projected s.q (s.count r j) 0 + projected s.q (s.count r j) 1
    else (12/s.k+1)*(12/s.k)
  else 0

/-- Required value of the linear constraint. -/
@[expose]
def target (r j : ℕ) := 12/s.k + radix s * goal s r j

/-- Number of choices that pass the linear constraint at one time column. -/
@[expose]
def fee (r j : ℕ) :=
  ways s.alphabet (2^(radix s)) (s.count r j) (weight s) (target s r j)

/-- Upper bound after identifying complementary choices in all columns at once. -/
@[expose]
def price (r : ℕ) := (multiply (fee s r) s.k + 1)/2

/-- Add the upper bounds over a list of parent records. -/
@[expose]
def bill : List ℕ → ℕ
  | [] => 0
  | r :: rs => price s r + bill rs

/-- Check the mass at each parent and the claimed upper bound. -/
@[expose]
def check (n : ℕ) :=
  s.parents.all (fun r => (List.range s.k).all
    (fun j => total (s.count r j) s.alphabet == 2*(12/s.k))) &&
    decide (bill s s.parents ≤ n)

end ConductorDescent.Pentagon.Count
