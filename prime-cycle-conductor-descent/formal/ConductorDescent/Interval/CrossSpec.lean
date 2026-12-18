module

public import ConductorDescent.Interval.MomentMirror

/-!
# Two opposite pairs in different rows

The two first moments at grade one are opposite. Each
row has its own further pair of opposite grades. The
trace at the first mark will determine the moment in
grade three.
-/

public section

namespace ConductorDescent.Interval.Cross

universe u v

open Finset Digits Triad Moment

/-- The grade rows 0125 and 0134. -/
@[expose]
def shape : Shape := ((1,2,5),(1,3,4))

/-- Sum of the second moments with the borrow on the opposite grade. -/
@[expose]
noncomputable def sumPair (r u : Data) : K := r.2 + reflect u.2

/-- Restrictions of the moment equations in differences one to three. -/
structure Laws (a b : K) (x r u t v : Data) : Prop where
  marks : a + b = bar (a + b)
  left : u.1 = reflect r.1
  right : v.1 = reflect t.1
  first : x.2 = x.1 * bar (a-b) + r.1 * bar x.1 + v.1 * bar t.1
  second : sumPair r u = r.1 * tr a - t.1 * bar x.1
  third : sumPair t v =
    t.1 * tr b + r.1 * x.1 + u.1 * bar r.1 - v.1 * bar x.1

end ConductorDescent.Interval.Cross
