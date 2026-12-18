module

public import ConductorDescent.Interval.NineSixProfiles

/-!
# Incompatibility of the marked profiles

The check uses both endpoint orders and all three
quotient bins.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

private theorem all_marked :
    (small.all fun a => small.all fun b => !pairSix a b) = true := by
  decide +kernel

theorem rejectSix {a b : Profile} (left : a ∈ small) (right : b ∈ small) :
    pairSix a b = false := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp all_marked a left) b right
  simpa using test

end ConductorDescent.Interval.Nine
