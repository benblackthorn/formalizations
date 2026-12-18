module

public import ConductorDescent.Interval.DoubleProfiles
import ConductorDescent.Interval.DoubleSound
import ConductorDescent.Interval.DoubleLaws
import ConductorDescent.Interval.DoubleComputation
import ConductorDescent.Interval.MomentSingleton

/-!
# No pair of grade rows 0115 and 0125

The first row has two copies of grade one. Only its
singletons at zero and five enter the lists of words.
-/

public section

namespace ConductorDescent.Interval.Double

universe u v

open Finset Digits Triad Moment

theorem exclude {G : Type u} [Group G] [Fintype G] (n : Fintype.card G = 27) :
    ¬ Third.Occurs G shape := by
  intro h
  obtain ⟨A,B,D,E,d,m⟩ := h.fibres n (by decide +kernel) (by decide)
  exact contradicted (y := (first B 1, second B 1)) (derive d)
    (Moment.singleton (i := 0) d.left (by decide))
    (Moment.singleton (i := 0) d.right (by decide))
    (Moment.singleton (i := 5) d.left (by decide))
    (Moment.singleton (i := 5) d.right (by decide))
    (Moment.singleton (i := 2) d.right (by decide))
    (Moment.singleton (i := 1) d.right (by decide))
    (checked m)

end ConductorDescent.Interval.Double
