module

public import Cyc22SquareTideZone35Draft0
public import Cyc22SquareTideZone35Draft48
public import Cyc22SquareTideZone35Draft96
public import Cyc22SquareTideZone35Draft144
public import Cyc22SquareTideZone35Draft192

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Zone35

/-- The union of the blocks of words for tile sizes 3 and 5. -/
@[expose] def slate : Book :=
  (((((set0 ∪ set6) ∪ (set12 ∪ set18)) ∪ ((set24 ∪ set30) ∪ (set36 ∪ set42))) ∪ (((set48 ∪ set54) ∪
    (set60 ∪ set66)) ∪ ((set72 ∪ set78) ∪ (set84 ∪ (set90 ∪ set96))))) ∪ ((((set102 ∪ set108) ∪
    (set114 ∪ set120)) ∪ ((set126 ∪ set132) ∪ (set138 ∪ (set144 ∪ set150)))) ∪ (((set156 ∪ set162)
    ∪ (set168 ∪ set174)) ∪ ((set180 ∪ set186) ∪ (set192 ∪ (set198 ∪ set204))))))

theorem permitted : faithful 3 5 slate :=
  (join_faithful (join_faithful (join_faithful (join_faithful (join_faithful pass0 pass6)
    (join_faithful pass12 pass18)) (join_faithful (join_faithful pass24 pass30) (join_faithful
    pass36 pass42))) (join_faithful (join_faithful (join_faithful pass48 pass54) (join_faithful
    pass60 pass66)) (join_faithful (join_faithful pass72 pass78) (join_faithful pass84
    (join_faithful pass90 pass96))))) (join_faithful (join_faithful (join_faithful (join_faithful
    pass102 pass108) (join_faithful pass114 pass120)) (join_faithful (join_faithful pass126
    pass132) (join_faithful pass138 (join_faithful pass144 pass150)))) (join_faithful
    (join_faithful (join_faithful pass156 pass162) (join_faithful pass168 pass174)) (join_faithful
    (join_faithful pass180 pass186) (join_faithful pass192 (join_faithful pass198 pass204))))))

end Zone35

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
