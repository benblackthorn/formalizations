module

public import Cyc22SquareKeelKernelTwo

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

theorem first_four {a b c d : Key} {M : Finset Key}
    (ne : Four a b c d) (m : M.card=5)
    (h : area (vane M) (fun z => vane M z*z) a b c d ≠ 0) :
    permits M {a,b,c,d} 7 2 := by
  intro v k e
  refine four_decide ne (by decide : 2≤2) k (quiet_vane e (by omega)) ?_ h
  simpa only [pow_one] using quiet_after e 1 (by omega)

theorem second_four {a b c d : Key} {M : Finset Key}
    (ne : Four a b c d) (m : M.card=5)
    (h : area (vane M) (fun z => z^2) a b c d ≠ 0) :
    permits M {a,b,c,d} 6 3 := by
  intro v k e
  exact four_decide ne (by decide : 2≤3) k (quiet_vane e (by omega)) (k 2 (by decide)) h

end Keel

end Regular

end Grading

end Cyc22.Rect
