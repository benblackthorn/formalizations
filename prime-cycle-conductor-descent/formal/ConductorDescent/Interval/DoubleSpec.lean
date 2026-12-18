module

public import ConductorDescent.Interval.MomentAlgebra

/-!
# The grade appearing twice in one row

For the grades 0115 and 0125 both marked positions
have multiplicity one. No singleton assumption is needed
on grade one of the first row.
-/

public section

namespace ConductorDescent.Interval.Double

universe u v

open Finset Digits Triad Moment

/-- The two rows with grades 0115 and 0125. -/
@[expose]
def shape : Shape := ((1,1,5),(1,2,5))

/-- Contributions to the equation at grade two from both endpoints. -/
@[expose]
noncomputable def cost (u v t : Data) : K := t.2 + reflect (u.2 + v.2)

/-- Moment conditions at grades zero, one, two and three. -/
structure Laws (a b u v t : Data) (x : K) : Prop where
  marks : a.1 + b.1 = bar (a.1 + b.1)
  linear : t.1 = reflect (u.1 + v.1)
  second : cost u v t = t.1 * tr b.1 + reflect u.1 * (a.1 - b.1)
  third : x * reflect (v.1 - u.1) + v.1 * bar t.1 = 0
  zero : tr (a.2 + b.2) =
    norm a.1 + norm b.1 + norm u.1 + norm v.1 + norm t.1 + norm x + norm x

end ConductorDescent.Interval.Double
