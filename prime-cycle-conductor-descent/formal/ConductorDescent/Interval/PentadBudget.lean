module

public import ConductorDescent.Interval.PentadCatalogue

/-!
# Charging a rare transition

If prices fall short at a pair of labels, charge the deficit to
the directed transition. Summing over the eight internal lags
uses each ordered pair of distinct sites in the same half once.
-/

public section

namespace ConductorDescent.Interval.Pentad

/-- The unpaid weight on a transition. -/
@[expose]
def shortage (w : Row) (q : Pair) (i j : Fin 5) : ℕ :=
  w.get (i-j) - (q.1.get i + q.2.get j)

/-- Sum over the five residues. -/
@[expose]
def five (f : Fin 5 → ℕ) : ℕ := f 0 + f 1 + f 2 + f 3 + f 4

/-- Include even the diagonal terms for an upper bound. -/
@[expose]
def available (w : Row) (q : Pair) (x : Row) : ℕ :=
  five fun i => five fun j => shortage w q i j * x.get i * x.get j

/-- A weight, prices on the four halves and a linear inequality for
the remaining lag vectors. -/
structure Charge where
  /-- Weight assigned to each directed difference modulo five. -/
  weight : Row
  /-- Source and target prices in the first half of the first row. -/
  one : Pair
  /-- Source and target prices in the second half of the first row. -/
  two : Pair
  /-- Source and target prices in the first half of the second row. -/
  three : Pair
  /-- Source and target prices in the second half of the second row. -/
  four : Pair
  /-- Coefficients on the left of the inequality for an internal lag. -/
  lhs : Row
  /-- Coefficients of the lag counts on the right of the inequality. -/
  rhs : Row
  /-- Constant allowance for each of the eight nonidentity internal lags. -/
  base : ℕ
  /-- Multiplier of the unpaid weight in the bound at each lag. -/
  factor : ℕ

namespace Charge

/-- Price paid in each of the eight internal lags. -/
@[expose]
def paid (c : Charge) (x y : Pair) : ℕ :=
  fee c.one x.1 x.1 + fee c.two x.2 x.2 + fee c.three y.1 y.1 + fee c.four y.2 y.2

/-- Upper bound on the unpaid weight across the eight internal lags. -/
@[expose]
def supply (c : Charge) (x y : Pair) : ℕ :=
  available c.weight c.one x.1 + available c.weight c.two x.2 +
    available c.weight c.three y.1 + available c.weight c.four y.2

/-- The indicated linear inequality holds at each lag but its sum fails. -/
@[expose]
def rulesOut (c : Charge) (x y : Pair) : Bool :=
  let z := total x y false
  (c.lhs.dot z > 8*c.base + c.rhs.dot z + c.factor * c.supply x y) &&
  (possible x y false covers).all fun h =>
    decide (c.lhs.dot h ≤ c.base + c.rhs.dot h + c.factor * (c.weight.dot h - c.paid x y))

end Charge

end ConductorDescent.Interval.Pentad
