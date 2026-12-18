module

public import ConductorDescent.Interval.FortyNineCriterion
import ConductorDescent.Interval.ThirdBinaryEnd
import ConductorDescent.Interval.PrismReject
import ConductorDescent.Interval.LiftConclude
import ConductorDescent.Interval.CubicFinish

/-!
# Descent at order twenty-seven

The two binary shapes are the last possibilities for
a normalized pair over the forty-nine letter alphabet
that does not already use seventh roots. The mixed
shape fails on three times. The equal shape would
require a lift ruled out by the high digit equations.
-/

public section

namespace ConductorDescent.Interval.FortyNine

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- Every normalized pair over the forty-nine roots at order 27 uses seventh roots. -/
theorem equality (n : Fintype.card G = 27) : normalizedPairs 49 G = normalizedPairs 7 G :=
  (Third.binary_criterion n).mpr
    ⟨Lift.conclude Cubic.left_blocked Cubic.right_blocked n,Prism.exclude n⟩

/-- The full conclusion for every odd alphabet with least prime seven. -/
theorem endpoint (n : Fintype.card G = 27) :
    ∀ k : ℕ, Odd k → 7 = k.minFac → (legendrePairs k G).Nonempty → Assembly.Result k 7 G :=
  (criterion n).mpr (equality n)

end ConductorDescent.Interval.FortyNine
