module

public import Cyc22SquareTideZone34Draft0
public import Cyc22SquareTideZone34Draft48
public import Cyc22SquareTideZone34Draft96
public import Cyc22SquareTideZone34Draft144
public import Cyc22SquareTideZone34Draft192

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

namespace Zone34

/-- The union of the blocks of words for tile sizes 3 and 4. -/
@[expose] def slate : Book :=
  (((((set0 ∪ set6) ∪ (set12 ∪ set18)) ∪ ((set24 ∪ set30) ∪ (set36 ∪ (set42 ∪ set48)))) ∪ (((set54
    ∪ set60) ∪ (set66 ∪ set72)) ∪ ((set78 ∪ set84) ∪ (set90 ∪ (set96 ∪ set102))))) ∪ ((((set108 ∪
    set114) ∪ (set120 ∪ set126)) ∪ ((set132 ∪ set138) ∪ (set144 ∪ (set150 ∪ set156)))) ∪ (((set162
    ∪ set168) ∪ (set174 ∪ set180)) ∪ ((set186 ∪ set192) ∪ (set198 ∪ (set204 ∪ set210))))))

theorem permitted : faithful 3 4 slate :=
  (join_faithful (join_faithful (join_faithful (join_faithful (join_faithful pass0 pass6)
    (join_faithful pass12 pass18)) (join_faithful (join_faithful pass24 pass30) (join_faithful
    pass36 (join_faithful pass42 pass48)))) (join_faithful (join_faithful (join_faithful pass54
    pass60) (join_faithful pass66 pass72)) (join_faithful (join_faithful pass78 pass84)
    (join_faithful pass90 (join_faithful pass96 pass102))))) (join_faithful (join_faithful
    (join_faithful (join_faithful pass108 pass114) (join_faithful pass120 pass126)) (join_faithful
    (join_faithful pass132 pass138) (join_faithful pass144 (join_faithful pass150 pass156))))
    (join_faithful (join_faithful (join_faithful pass162 pass168) (join_faithful pass174 pass180))
    (join_faithful (join_faithful pass186 pass192) (join_faithful pass198 (join_faithful pass204
    pass210))))))

end Zone34

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
