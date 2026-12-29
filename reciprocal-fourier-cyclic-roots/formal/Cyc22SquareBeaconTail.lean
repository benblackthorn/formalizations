module

public import Cyc22SquareBeaconSeries

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Panel.Beacon

/-- Sum of inverse characters over the given subset. -/
@[expose] noncomputable def beam (q : ℂ) (S : Finset Key) (z : Key) :=
  ∑ t∈S,W q (-z*t)

/-- Doubled inverse character sum with a correction at frequency zero. -/
@[expose] noncomputable def tailEntry (q : ℂ) (N : Finset Key) (z : Key) :=
  2*beam q N z - if z=0 then 11 else 0

/-- Values supported on the holes plus the signed contribution of the second layer. -/
@[expose] noncomputable def restored (N H : Finset Key) (c : ℂ) (d : Key → ℂ) (t : Key) :=
  (if t∈H then d t else 0) + (if t∈N then 2*c else 0) - c

theorem prune (q : ℂ) (S : Finset Key) (d : Key → ℂ) (z : Key) :
    (∑ t : Key,(if t∈S then d t else 0)*W q (-z*t)) =
    ∑ t∈S,d t*W q (-z*t) := by
  calc
    _ = ∑ t∈Finset.univ.filter (fun x => x∈S),d t*W q (-z*t) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t∈S <;> simp [h]
    _ = _ := by
      rw [show Finset.univ.filter (fun x => x∈S)=S by ext; simp]

end Panel.Beacon

end Singleton

end Regular

end Grading

end Cyc22.Rect
