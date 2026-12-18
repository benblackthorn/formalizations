module

public import ConductorDescent.Applications.PooledCases
public import ConductorDescent.Applications.PooledClashes
public import ConductorDescent.Applications.CenteredDigits

/-!
# Searching for a unit multiplier

A nonunit multiplier is allowed only when neither resulting
height row occupies all four codes. The mark provides code zero.
The modified tests keep the original product constraints.
-/

public section

namespace ConductorDescent.UnitLift

open Motion Pooled

/-- Allocations attaining one code on a specified row. -/
@[expose]
def attained (x : List ℕ) (d r k : ℕ) : ℕ :=
  Plane.unionList (fun i => if height d i % 4 = k then present x r i else 0) (Pooled.signed x)

/-- Allocations attaining all three nonzero codes on this row. -/
@[expose]
def broad (x : List ℕ) (d r : ℕ) : ℕ :=
  attained x d r 1 &&& attained x d r 2 &&& attained x d r 3

/-- A clash, or a nonunit multiplier with a full row. -/
@[expose]
def rejected (x : List ℕ) (d : ℕ) : ℕ :=
  let c := Plane.unionList (clash x d) (bins x)
  if factor d = 1 then c else c ||| broad x d 0 ||| broad x d 1

/-- Every multiplier in the interval fails. -/
@[expose]
def failures (x : List ℕ) : ℕ → ℕ
  | 0 => Pooled.all x
  | d + 1 => failures x d &&& rejected x (d + 1)

/-- The candidates that need the separate exceptional-case argument. -/
@[expose]
def survivors (x : List ℕ) : ℕ :=
  omitBits (failures x 12) (Plane.unionList (bad x) (bins x))

/-- Every survivor belongs to the original exceptional list. -/
@[expose]
def covered (x : List ℕ) : Bool :=
  omitBits (survivors x) (exceptions x) == 0

end ConductorDescent.UnitLift
