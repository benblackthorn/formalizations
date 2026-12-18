module

public import ConductorDescent.Interval.PrismWords

/-!
# Testing an ordered pair of even-grade profiles

The leading colour has lost the marked site. The first
row has two copies and the second one copy of each other
colour.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- Multiplicities in the even grade of a row with n copies. -/
@[expose]
def marks (n : ℕ) := [n-1,n,n,n,n,n,n]

/-- Spectra for a given even-grade profile. -/
@[expose]
def candidates (n : ℕ) (x : Nine.Triple) := (words x (marks n)).map transform

/-- No spectrum pair has the necessary trace. -/
@[expose]
def reject (x y : Nine.Triple) : Bool :=
  let r := candidates 1 y
  (candidates 2 x).all fun a => r.all fun b => !(passes a b)

end ConductorDescent.Interval.Prism
