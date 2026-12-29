module

public import Cyc22SquareKeelRatio

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem full_image (x : FullFrame) (i : Fin 5) :
    travel (fullMap x) (prongs i) =
      {x.2.1,fullSpan x.2.2+x.2.1,fullSpan x.2.2*ratioWord i+x.2.1} := by
  simp [travel,prongs,moveKey,fullMap]

theorem prong_image (x : FullFrame) (i : Fin 5) :
    (travel (fullMap x) (prongs i)).erase x.2.1 =
      {fullSpan x.2.2+x.2.1,fullSpan x.2.2*ratioWord i+x.2.1} := by
  have first : fullSpan x.2.2+x.2.1≠x.2.1 := by
    intro e
    exact full_nz x.2.2 (add_right_cancel (e.trans (zero_add _).symm))
  have last : fullSpan x.2.2*ratioWord i+x.2.1≠x.2.1 := by
    intro e
    exact mul_ne_zero (full_nz x.2.2) (ratio_distinct i).1
      (add_right_cancel (e.trans (zero_add _).symm))
  rw [full_image]
  exact Finset.erase_insert (by simp [Ne.symm first,Ne.symm last])

theorem base_image (x : FullFrame) :
    travel (fullMap x) {0}={x.2.1} := by simp [travel,moveKey,fullMap]

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
