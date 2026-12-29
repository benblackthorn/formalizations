module

public import RFT31LagKeyStatement
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

open Mod60 Mod60.LagKey

/-- Three natural numbers used to count lag symbols. -/
abbrev Triple := ℕ × ℕ × ℕ

/-- Three multiplicities in one existing lag-key list. -/
abbrev tick (z : ℤ) : Triple :=
  (if z = 2459 then 1 else 0, if z = 7501 then 1 else 0, if z = 6777 then 1 else 0)

/-- Add the first two counts and require both final flags to equal one. -/
abbrev combine (u v : Triple) : Triple :=
  (u.1 + v.1, u.2.1 + v.2.1, if u.2.2 = 1 ∧ v.2.2 = 1 then 1 else 0)

/-- Sum of symbol contributions for one strand and lag. -/
noncomputable abbrev perRow (X : Digits) (b : Bool) (d : Time) : Triple :=
  ∑ j : Time, tick (symbol X b d j)

/-- The last count compares A and B at the SAME d. -/
noncomputable abbrev perLag (X : Digits) (d : Time) : Triple :=
  combine (perRow X false d) (perRow X true d)

/-- Total of the lag contributions over all unit lags. -/
noncomputable abbrev score (X : Digits) : Triple :=
  ∑ d : Timeˣ, perLag X d

/-- Successive accumulation of the three counts along a strand. -/
@[expose] def walk (X : Digits) (b : Bool) (d : Time) : ℕ → Triple
  | 0 => 0
  | j+1 => walk X b d j + tick (symbol X b d j)

/-- Combine both length-26 strand counts at the selected lag. -/
abbrev probe (X : Digits) (d : Time) : Triple :=
  combine (walk X false d 26) (walk X true d 26)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts
