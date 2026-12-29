module

public import Cyc22SquareKeelBranches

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

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

theorem tier75_card {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (tier q 7 5).card=1742400 := by
  rw [tier75_eq hq,Finset.card_union_of_disjoint rainfall,sands_size,ponds_size]

theorem weight_after_twins {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    Wt q 9=4598000+2*((tier q 6 5).card:ℤ) := by
  rw [weight_after_pair hq,tier75_card hq]
  norm_num; ring

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
