module

public import Cyc22SquareBeaconTail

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

/-- The spike is present precisely at the original singleton key.
Never discard it because the long layer contains seven elements. -/
theorem inverse_row {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (N H : Finset Key) (c : ℂ) (d : Key → ℂ) (z : Key) :
    reverseWave q (restored N H c d) z =
      (∑ t∈H,d t*W q (-z*t))+c*tailEntry q N z := by
  unfold reverseWave restored
  simp only [sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [prune q H d,prune q N (fun _ => 2*c),← Finset.mul_sum,← Finset.mul_sum,
    crest_trace hq]
  unfold tailEntry beam
  ring

end Panel.Beacon

end Singleton

end Regular

end Grading

end Cyc22.Rect
