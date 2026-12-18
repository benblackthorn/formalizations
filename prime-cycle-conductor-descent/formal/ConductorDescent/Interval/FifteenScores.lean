module

public import ConductorDescent.Interval.FifteenLabels

/-!
# Two lag statistics for lifting the ternary patterns

For a fixed fifth-root difference the three weights on the ternary
differences sum to nine times the modulus. Thus each corrected lag with
equal colour counts in every fifth-root difference has a fixed total
weight. Subtracting the two corrections leaves 48 times the modulus
for each of the two lags.
-/

public section

namespace ConductorDescent.Interval.Fifteen

/-- Separate small moduli for the two ternary classes. -/
@[expose]
def modulus (large : Bool) : ℕ := if large then 977 else 509

/-- The four nonzero fifth-root differences receive four weights at
each lag. The proof requires only the equal totals across the three
ternary colours and the finite separation checked in `FifteenFilter`. -/
@[expose]
def weight (large : Bool) (t : Fin 8) : Fin 5 → ℕ :=
  if large then
    if t = 1 then ![0, 537, 576, 358, 73] else ![0, 924, 228, 534, 217]
  else
    if t = 1 then ![0, 428, 51, 147, 193] else ![0, 102, 111, 138, 185]

/-- Use the ternary coefficients minus three, one and two with a common
offset to keep every term nonnegative. -/
@[expose]
def term (large : Bool) (t : Fin 8) (x : Fin 3) (y : Fin 5) : ℕ :=
  let w := weight large t y
  let c := 3 * modulus large
  if x = 0 then c - 3 * w else c + x.val * w

/-- One row's contribution at one lag, omitting the correction. -/
@[expose]
def lagScore (large : Bool) (t : Fin 8) (W : Ternary.Word) (U : Labels) : ℕ :=
  ∑ x, term large t (W x - W (x + t)) (U x - U (x + t))

/-- Total weight at lags one and two. -/
@[expose]
def score (large : Bool) (s : Fin 3) (U : Labels) : ℕ :=
  lagScore large 1 (pattern s) U + lagScore large 2 (pattern s) U

theorem term_sum : ∀ large t y, term large t 0 y + term large t 1 y + term large t 2 y =
    9 * modulus large := by decide +kernel

theorem correction : ∀ large t, term large t 0 0 = 3 * modulus large := by decide

end ConductorDescent.Interval.Fifteen
