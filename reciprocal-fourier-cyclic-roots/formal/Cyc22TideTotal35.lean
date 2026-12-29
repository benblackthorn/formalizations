module

public import Cyc22SquareTideZone35Ledger
public import Cyc22TideSums

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35

private theorem pay0 : Sums.priced set0 404523950668 405182456137 550 := by
  unfold Sums.priced
  decide +kernel

private theorem pay6 : Sums.priced set6 405182456137 411272586761 400 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLLL : Sums.priced
    (set0 ∪ set6)
    404523950668 411272586761 950 :=
  Sums.merge pay0 pay6 (by decide) (by decide)

private theorem pay12 : Sums.priced set12 411272586761 1892323363468 500 := by
  unfold Sums.priced
  decide +kernel

private theorem pay18 : Sums.priced set18 1892323363468 1892327558662 550 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLLR : Sums.priced
    (set12 ∪ set18)
    411272586761 1892327558662 1050 :=
  Sums.merge pay12 pay18 (by decide) (by decide)

private theorem payLLL : Sums.priced
    ((set0 ∪ set6) ∪ (set12 ∪ set18))
    404523950668 1892327558662 2000 :=
  Sums.merge payLLLL payLLLR (by decide) (by decide)

private theorem pay24 : Sums.priced set24 1892327558662 1892855947354 500 := by
  unfold Sums.priced
  decide +kernel

private theorem pay30 : Sums.priced set30 1892855947354 1893392818266 550 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLRL : Sums.priced
    (set24 ∪ set30)
    1892327558662 1893392818266 1050 :=
  Sums.merge pay24 pay30 (by decide) (by decide)

private theorem pay36 : Sums.priced set36 1893392818266 1894412034826 550 := by
  unfold Sums.priced
  decide +kernel

private theorem pay42 : Sums.priced set42 1894412034826 1894412126860 600 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLRR : Sums.priced
    (set36 ∪ set42)
    1893392818266 1894412126860 1150 :=
  Sums.merge pay36 pay42 (by decide) (by decide)

private theorem payLLR : Sums.priced
    ((set24 ∪ set30) ∪ (set36 ∪ set42))
    1892327558662 1894412126860 2200 :=
  Sums.merge payLLRL payLLRR (by decide) (by decide)

private theorem payLL : Sums.priced
    (((set0 ∪ set6) ∪ (set12 ∪ set18)) ∪ ((set24 ∪ set30) ∪ (set36 ∪ set42)))
    404523950668 1894412126860 4200 :=
  Sums.merge payLLL payLLR (by decide) (by decide)

private theorem pay48 : Sums.priced set48 1894412126860 1896614044834 450 := by
  unfold Sums.priced
  decide +kernel

private theorem pay54 : Sums.priced set54 1896614044834 2012792071553 500 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRLL : Sums.priced
    (set48 ∪ set54)
    1894412126860 2012792071553 950 :=
  Sums.merge pay48 pay54 (by decide) (by decide)

private theorem pay60 : Sums.priced set60 2012792071553 2017435165512 450 := by
  unfold Sums.priced
  decide +kernel

private theorem pay66 : Sums.priced set66 2017435165512 3102472342674 500 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRLR : Sums.priced
    (set60 ∪ set66)
    2012792071553 3102472342674 950 :=
  Sums.merge pay60 pay66 (by decide) (by decide)

private theorem payLRL : Sums.priced
    ((set48 ∪ set54) ∪ (set60 ∪ set66))
    1894412126860 3102472342674 1900 :=
  Sums.merge payLRLL payLRLR (by decide) (by decide)

private theorem pay72 : Sums.priced set72 3102472342674 4897047159624 450 := by
  unfold Sums.priced
  decide +kernel

private theorem pay78 : Sums.priced set78 4897047159624 4898657771595 440 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRRL : Sums.priced
    (set72 ∪ set78)
    3102472342674 4898657771595 890 :=
  Sums.merge pay72 pay78 (by decide) (by decide)

private theorem pay84 : Sums.priced set84 4898657771595 4898657771622 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay90 : Sums.priced set90 4898657771622 4898657771667 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay96 : Sums.priced set96 4898657771667 4898657771724 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRRRR : Sums.priced
    (set90 ∪ set96)
    4898657771622 4898657771724 240 :=
  Sums.merge pay90 pay96 (by decide) (by decide)

private theorem payLRRR : Sums.priced
    (set84 ∪ (set90 ∪ set96))
    4898657771595 4898657771724 360 :=
  Sums.merge pay84 payLRRRR (by decide) (by decide)

private theorem payLRR : Sums.priced
    ((set72 ∪ set78) ∪ (set84 ∪ (set90 ∪ set96)))
    3102472342674 4898657771724 1250 :=
  Sums.merge payLRRL payLRRR (by decide) (by decide)

private theorem payLR : Sums.priced
    (((set48 ∪ set54) ∪ (set60 ∪ set66)) ∪ ((set72 ∪ set78) ∪ (set84 ∪ (set90 ∪ set96))))
    1894412126860 4898657771724 3150 :=
  Sums.merge payLRL payLRR (by decide) (by decide)

private theorem payL : Sums.priced
    ((((set0 ∪ set6) ∪ (set12 ∪ set18)) ∪ ((set24 ∪ set30) ∪ (set36 ∪ set42))) ∪ (((set48
   ∪ set54) ∪ (set60 ∪ set66)) ∪ ((set72 ∪ set78) ∪ (set84 ∪ (set90 ∪ set96)))))
    404523950668 4898657771724 7350 :=
  Sums.merge payLL payLR (by decide) (by decide)

private theorem pay102 : Sums.priced set102 4898657771724 4898657771852 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay108 : Sums.priced set108 4898657771852 4898657772106 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLLL : Sums.priced
    (set102 ∪ set108)
    4898657771724 4898657772106 240 :=
  Sums.merge pay102 pay108 (by decide) (by decide)

private theorem pay114 : Sums.priced set114 4898657772106 4898657772291 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay120 : Sums.priced set120 4898657772291 4898657772305 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLLR : Sums.priced
    (set114 ∪ set120)
    4898657772106 4898657772305 240 :=
  Sums.merge pay114 pay120 (by decide) (by decide)

private theorem payRLL : Sums.priced
    ((set102 ∪ set108) ∪ (set114 ∪ set120))
    4898657771724 4898657772305 480 :=
  Sums.merge payRLLL payRLLR (by decide) (by decide)

private theorem pay126 : Sums.priced set126 4898657772305 4898657772324 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay132 : Sums.priced set132 4898657772324 4898657772360 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLRL : Sums.priced
    (set126 ∪ set132)
    4898657772305 4898657772360 240 :=
  Sums.merge pay126 pay132 (by decide) (by decide)

private theorem pay138 : Sums.priced set138 4898657772360 4898657772424 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay144 : Sums.priced set144 4898657772424 4898657772617 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay150 : Sums.priced set150 4898657772617 4898657772706 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLRRR : Sums.priced
    (set144 ∪ set150)
    4898657772424 4898657772706 240 :=
  Sums.merge pay144 pay150 (by decide) (by decide)

private theorem payRLRR : Sums.priced
    (set138 ∪ (set144 ∪ set150))
    4898657772360 4898657772706 360 :=
  Sums.merge pay138 payRLRRR (by decide) (by decide)

private theorem payRLR : Sums.priced
    ((set126 ∪ set132) ∪ (set138 ∪ (set144 ∪ set150)))
    4898657772305 4898657772706 600 :=
  Sums.merge payRLRL payRLRR (by decide) (by decide)

private theorem payRL : Sums.priced
    (((set102 ∪ set108) ∪ (set114 ∪ set120)) ∪ ((set126 ∪ set132) ∪ (set138 ∪ (set144 ∪
   set150))))
    4898657771724 4898657772706 1080 :=
  Sums.merge payRLL payRLR (by decide) (by decide)

private theorem pay156 : Sums.priced set156 4898657772706 4898657773074 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay162 : Sums.priced set162 4898657773074 4898657773320 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRLL : Sums.priced
    (set156 ∪ set162)
    4898657772706 4898657773320 240 :=
  Sums.merge pay156 pay162 (by decide) (by decide)

private theorem pay168 : Sums.priced set168 4898657773320 4898657863723 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay174 : Sums.priced set174 4898657863723 4898657863829 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRLR : Sums.priced
    (set168 ∪ set174)
    4898657773320 4898657863829 240 :=
  Sums.merge pay168 pay174 (by decide) (by decide)

private theorem payRRL : Sums.priced
    ((set156 ∪ set162) ∪ (set168 ∪ set174))
    4898657772706 4898657863829 480 :=
  Sums.merge payRRLL payRRLR (by decide) (by decide)

private theorem pay180 : Sums.priced set180 4898657863829 4898657863961 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay186 : Sums.priced set186 4898657863961 4898657864132 110 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRRL : Sums.priced
    (set180 ∪ set186)
    4898657863829 4898657864132 230 :=
  Sums.merge pay180 pay186 (by decide) (by decide)

private theorem pay192 : Sums.priced set192 4898657864132 4898657864786 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay198 : Sums.priced set198 4898657864786 4898670355618 350 := by
  unfold Sums.priced
  decide +kernel

private theorem pay204 : Sums.priced set204 4898670355618 4898670448135 250 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRRRR : Sums.priced
    (set198 ∪ set204)
    4898657864786 4898670448135 600 :=
  Sums.merge pay198 pay204 (by decide) (by decide)

private theorem payRRRR : Sums.priced
    (set192 ∪ (set198 ∪ set204))
    4898657864132 4898670448135 720 :=
  Sums.merge pay192 payRRRRR (by decide) (by decide)

private theorem payRRR : Sums.priced
    ((set180 ∪ set186) ∪ (set192 ∪ (set198 ∪ set204)))
    4898657863829 4898670448135 950 :=
  Sums.merge payRRRL payRRRR (by decide) (by decide)

private theorem payRR : Sums.priced
    (((set156 ∪ set162) ∪ (set168 ∪ set174)) ∪ ((set180 ∪ set186) ∪ (set192 ∪ (set198 ∪
   set204))))
    4898657772706 4898670448135 1430 :=
  Sums.merge payRRL payRRR (by decide) (by decide)

private theorem payR : Sums.priced
    ((((set102 ∪ set108) ∪ (set114 ∪ set120)) ∪ ((set126 ∪ set132) ∪ (set138 ∪ (set144 ∪
   set150)))) ∪ (((set156 ∪ set162) ∪ (set168 ∪ set174)) ∪ ((set180 ∪ set186) ∪ (set192 ∪
   (set198 ∪ set204)))))
    4898657771724 4898670448135 2510 :=
  Sums.merge payRL payRR (by decide) (by decide)

private theorem payRoot : Sums.priced
    (((((set0 ∪ set6) ∪ (set12 ∪ set18)) ∪ ((set24 ∪ set30) ∪ (set36 ∪ set42))) ∪ (((set48
   ∪ set54) ∪ (set60 ∪ set66)) ∪ ((set72 ∪ set78) ∪ (set84 ∪ (set90 ∪ set96))))) ∪
   ((((set102 ∪ set108) ∪ (set114 ∪ set120)) ∪ ((set126 ∪ set132) ∪ (set138 ∪ (set144 ∪
   set150)))) ∪ (((set156 ∪ set162) ∪ (set168 ∪ set174)) ∪ ((set180 ∪ set186) ∪ (set192 ∪
   (set198 ∪ set204))))))
    404523950668 4898670448135 9860 :=
  Sums.merge payL payR (by decide) (by decide)

/-- Sum of the checked orbit prices for this ledger. -/
theorem total_price : actualPrice 5 slate = 2386120 := by
  exact Sums.finish (s := 5) (k := 2386120) payRoot (by decide)

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone35
