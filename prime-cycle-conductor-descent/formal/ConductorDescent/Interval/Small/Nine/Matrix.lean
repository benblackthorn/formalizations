module

public import ConductorDescent.Interval.Small.Nine.Digits
public import ConductorDescent.Interval.Small.Nine.Window

/-!
# A matrix of quotient weights and one selector per ordered pair
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

/-- Sum a function over the nine site indices from zero through eight. -/
@[expose]
def nine (f : ℕ → ℕ) :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8)))))))

/-- Single bit selecting the ordered pair (a,b) in the packed dot product. -/
@[expose]
def edge (a b : ℕ) : ℕ := 1 <<< (58 * (80 - (9 * a + b)))

/-- Pack the 81 shifted pair weights in row order with 58 bits per entry. -/
@[expose]
def matrix (f : ℕ → ℕ) : ℕ :=
  nine fun i => nine fun j => amount (f i) (f j) <<< (58 * (9*i + j))

end ConductorDescent.Interval.Small.NineSites
