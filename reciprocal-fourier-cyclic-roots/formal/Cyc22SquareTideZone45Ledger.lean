module

public import Cyc22SquareTideZone45Draft0
public import Cyc22SquareTideZone45Draft48
public import Cyc22SquareTideZone45Draft96
public import Cyc22SquareTideZone45Draft144
public import Cyc22SquareTideZone45Draft192
public import Cyc22SquareTideZone45Draft240
public import Cyc22SquareTideZone45Draft288
public import Cyc22SquareTideZone45Draft336
public import Cyc22SquareTideZone45Draft384
public import Cyc22SquareTideZone45Draft432
public import Cyc22SquareTideZone45Draft480
public import Cyc22SquareTideZone45Draft528
public import Cyc22SquareTideZone45Draft576
public import Cyc22SquareTideZone45Draft624
public import Cyc22SquareTideZone45Draft672
public import Cyc22SquareTideZone45Draft720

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

namespace Zone45

/-- The union of the blocks of words for tile sizes 4 and 5. -/
@[expose] def slate : Book :=
  ((((((set0 ∪ (set6 ∪ set12)) ∪ ((set18 ∪ set24) ∪ (set30 ∪ set36))) ∪ (((set42 ∪ set48) ∪ (set54
    ∪ set60)) ∪ ((set66 ∪ set72) ∪ (set78 ∪ set84)))) ∪ (((set90 ∪ (set96 ∪ set102)) ∪ ((set108 ∪
    set114) ∪ (set120 ∪ set126))) ∪ (((set132 ∪ set138) ∪ (set144 ∪ set150)) ∪ ((set156 ∪ set162) ∪
    (set168 ∪ set174))))) ∪ ((((set180 ∪ (set186 ∪ set192)) ∪ ((set198 ∪ set204) ∪ (set210 ∪
    set216))) ∪ (((set222 ∪ set228) ∪ (set234 ∪ set240)) ∪ ((set246 ∪ set252) ∪ (set258 ∪
    set264)))) ∪ ((((set270 ∪ set276) ∪ (set282 ∪ set288)) ∪ ((set294 ∪ set300) ∪ (set306 ∪
    set312))) ∪ (((set318 ∪ set324) ∪ (set330 ∪ set336)) ∪ ((set342 ∪ set348) ∪ (set354 ∪
    set360)))))) ∪ (((((set366 ∪ (set372 ∪ set378)) ∪ ((set384 ∪ set390) ∪ (set396 ∪ set402))) ∪
    (((set408 ∪ set414) ∪ (set420 ∪ set426)) ∪ ((set432 ∪ set438) ∪ (set444 ∪ set450)))) ∪
    ((((set456 ∪ set462) ∪ (set468 ∪ set474)) ∪ ((set480 ∪ set486) ∪ (set492 ∪ set498))) ∪
    (((set504 ∪ set510) ∪ (set516 ∪ set522)) ∪ ((set528 ∪ set534) ∪ (set540 ∪ set546))))) ∪
    ((((set552 ∪ (set558 ∪ set564)) ∪ ((set570 ∪ set576) ∪ (set582 ∪ set588))) ∪ (((set594 ∪
    set600) ∪ (set606 ∪ set612)) ∪ ((set618 ∪ set624) ∪ (set630 ∪ set636)))) ∪ ((((set642 ∪ set648)
    ∪ (set654 ∪ set660)) ∪ ((set666 ∪ set672) ∪ (set678 ∪ set684))) ∪ (((set690 ∪ set696) ∪ (set702
    ∪ set708)) ∪ ((set714 ∪ set720) ∪ (set726 ∪ set732)))))))

theorem permitted : faithful 4 5 slate :=
  (join_faithful (join_faithful (join_faithful (join_faithful (join_faithful (join_faithful pass0
    (join_faithful pass6 pass12)) (join_faithful (join_faithful pass18 pass24) (join_faithful
    pass30 pass36))) (join_faithful (join_faithful (join_faithful pass42 pass48) (join_faithful
    pass54 pass60)) (join_faithful (join_faithful pass66 pass72) (join_faithful pass78 pass84))))
    (join_faithful (join_faithful (join_faithful pass90 (join_faithful pass96 pass102))
    (join_faithful (join_faithful pass108 pass114) (join_faithful pass120 pass126))) (join_faithful
    (join_faithful (join_faithful pass132 pass138) (join_faithful pass144 pass150)) (join_faithful
    (join_faithful pass156 pass162) (join_faithful pass168 pass174))))) (join_faithful
    (join_faithful (join_faithful (join_faithful pass180 (join_faithful pass186 pass192))
    (join_faithful (join_faithful pass198 pass204) (join_faithful pass210 pass216))) (join_faithful
    (join_faithful (join_faithful pass222 pass228) (join_faithful pass234 pass240)) (join_faithful
    (join_faithful pass246 pass252) (join_faithful pass258 pass264)))) (join_faithful
    (join_faithful (join_faithful (join_faithful pass270 pass276) (join_faithful pass282 pass288))
    (join_faithful (join_faithful pass294 pass300) (join_faithful pass306 pass312))) (join_faithful
    (join_faithful (join_faithful pass318 pass324) (join_faithful pass330 pass336)) (join_faithful
    (join_faithful pass342 pass348) (join_faithful pass354 pass360)))))) (join_faithful
    (join_faithful (join_faithful (join_faithful (join_faithful pass366 (join_faithful pass372
    pass378)) (join_faithful (join_faithful pass384 pass390) (join_faithful pass396 pass402)))
    (join_faithful (join_faithful (join_faithful pass408 pass414) (join_faithful pass420 pass426))
    (join_faithful (join_faithful pass432 pass438) (join_faithful pass444 pass450))))
    (join_faithful (join_faithful (join_faithful (join_faithful pass456 pass462) (join_faithful
    pass468 pass474)) (join_faithful (join_faithful pass480 pass486) (join_faithful pass492
    pass498))) (join_faithful (join_faithful (join_faithful pass504 pass510) (join_faithful pass516
    pass522)) (join_faithful (join_faithful pass528 pass534) (join_faithful pass540 pass546)))))
    (join_faithful (join_faithful (join_faithful (join_faithful pass552 (join_faithful pass558
    pass564)) (join_faithful (join_faithful pass570 pass576) (join_faithful pass582 pass588)))
    (join_faithful (join_faithful (join_faithful pass594 pass600) (join_faithful pass606 pass612))
    (join_faithful (join_faithful pass618 pass624) (join_faithful pass630 pass636))))
    (join_faithful (join_faithful (join_faithful (join_faithful pass642 pass648) (join_faithful
    pass654 pass660)) (join_faithful (join_faithful pass666 pass672) (join_faithful pass678
    pass684))) (join_faithful (join_faithful (join_faithful pass690 pass696) (join_faithful pass702
    pass708)) (join_faithful (join_faithful pass714 pass720) (join_faithful pass726 pass732)))))))

end Zone45

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
