module

public import Mathlib.Data.Nat.Notation

/-!
# Exponent lists for the four possible signed inventories
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

/-- A punctured q-cycle followed by a freely rotated cycle. -/
@[expose]
def cut (q i t : ℕ) : ℕ :=
  if t + 1 < q then (t + 1) * (105 / q) else i + (t + 1 - q) * (105 / (10 - q))

/-- A singleton, a triangle and a pentagon. -/
@[expose]
def full (i j t : ℕ) : ℕ :=
  if t = 0 then 0 else if t < 4 then i + (t - 1) * 35 else j + (t - 4) * 21

/-- A free cycle is in the base coset, or starts a second coset. -/
@[expose]
def offset (width i : ℕ) := if i < width then i else 105

/-- The first three ranges have negative sum. For the other lists
the triangle and pentagon are allowed to start new cosets. -/
@[expose]
def word (n : ℕ) : ℕ → ℕ :=
  if n < 16 then cut 3 (offset 15 n)
  else if n < 38 then cut 5 (offset 21 (n - 16))
  else if n < 74 then cut 7 (offset 35 (n - 38))
  else if n < 844 then full ((n - 74) / 22) (offset 21 ((n - 74) % 22))
  else if n < 865 then full 105 (n - 844)
  else if n < 886 then full 105 (105 + (n - 865))
  else full 105 210

end ConductorDescent.Interval.Small.NineSites
