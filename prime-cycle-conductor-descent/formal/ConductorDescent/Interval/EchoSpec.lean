module

public import ConductorDescent.Interval.EchoHits

/-!
# Two copies of the grade row 0125

The paired grades two and five control the grade-one
entry through the equation in difference three. The
remaining equations recover the two marked entries.
-/

public section

namespace ConductorDescent.Interval.Echo

universe u v

open Finset Digits Triad Moment

/-- The two equal grade lists. -/
@[expose]
def shape : Shape := ((1,2,5),(1,2,5))

/-- Second moment expression at grade two. -/
@[expose]
noncomputable def cost (r s u v : Data) : K := r.2 + s.2 + reflect (u.2 + v.2)

/-- Necessary conditions in the two equal grade lists. -/
structure Laws (a b : K) (x r s u v : Data) : Prop where
  marks : a + b = bar (a+b)
  linear : u.1 + v.1 = reflect (r.1 + s.1)
  third : x.1 * reflect (u.1 - v.1) + (u.1 * bar r.1 + v.1 * bar s.1) = 0
  first : x.2 = x.1 * bar (a-b) + (r.1-s.1) * bar x.1
  second : cost r s u v =
    (r.1+s.1) * tr b + r.1 * bar (a-b) + reflect u.1 * (a-b)
  equal : count 1 a b x.1 r.1 s.1 u.1 v.1 = count 5 a b x.1 r.1 s.1 u.1 v.1

end ConductorDescent.Interval.Echo
