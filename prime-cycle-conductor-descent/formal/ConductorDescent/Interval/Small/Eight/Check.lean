module

public import ConductorDescent.Interval.Small.Eight.Banks
public import ConductorDescent.Interval.Small.Eight.Selectors
public import ConductorDescent.Interval.Small.Nine.Test

/-!
# Checking the two quotient types
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open NineSites

/-- Check which lists can remain for a given cyclic quotient sum. -/
@[expose]
def cyclicList (n u : ℕ) : Bool :=
  if isolated (if u < bound then bound-u else u-bound) then n == 716 else n ≤ 700

/-- Check the three possible lists and the extra spread condition on list 700. -/
@[expose]
def kleinList (n x y : ℕ) : Bool := n == 0 || n == 716 || (n == 700 && spread x y)

/-- Check both order-four quotient types for the chosen pair of masks. -/
@[expose]
def refined (n v x y : ℕ) : Bool :=
  let u := dot v (selector true x y)
  accept labelC u bound (cyclicList n u) &&
    accept labelV (dot v (selector false x y)) bound (kleinList n x y)

/-- Test the first mask and, if the sign is deferred, all compatible refinements. -/
@[expose]
def initial (n v x : ℕ) : Bool :=
  accept labelD (dot v (select (across x))) threshold
    ((masks.filter (split x)).all (refined n v x))

/-- Test one exponent list against every allowed first mask. -/
@[expose]
def checkList (n : ℕ) : Bool := masks.all (initial n (matrix (word n)))

/-- Check the m consecutive exponent lists starting at i. -/
@[expose]
def run (i m : ℕ) : Bool := (List.range' i m).all checkList

end ConductorDescent.Interval.Small.EightSites
