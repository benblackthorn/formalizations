module

public import Cyc22SquareTideZone25Ledger
public import Cyc22TideSums

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone25

private theorem pay0 : Sums.priced set0 405056717827 1890654028041 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay6 : Sums.priced set6 1890654028041 1892453384580 500 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLL : Sums.priced
    (set0 ∪ set6)
    405056717827 1892453384580 800 :=
  Sums.merge pay0 pay6 (by decide) (by decide)

private theorem pay12 : Sums.priced set12 1892453384580 1893392908806 550 := by
  unfold Sums.priced
  decide +kernel

private theorem pay18 : Sums.priced set18 1893392908806 2011038941329 500 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLR : Sums.priced
    (set12 ∪ set18)
    1892453384580 2011038941329 1050 :=
  Sums.merge pay12 pay18 (by decide) (by decide)

private theorem payLL : Sums.priced
    ((set0 ∪ set6) ∪ (set12 ∪ set18))
    405056717827 2011038941329 1850 :=
  Sums.merge payLLL payLLR (by decide) (by decide)

private theorem pay24 : Sums.priced set24 2011038941329 2072288362641 275 := by
  unfold Sums.priced
  decide +kernel

private theorem pay30 : Sums.priced set30 2072288362641 2073345327369 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRL : Sums.priced
    (set24 ∪ set30)
    2011038941329 2073345327369 425 :=
  Sums.merge pay24 pay30 (by decide) (by decide)

private theorem pay36 : Sums.priced set36 2073345327369 2075484422289 200 := by
  unfold Sums.priced
  decide +kernel

private theorem pay42 : Sums.priced set42 2075484422289 3102371676677 200 := by
  unfold Sums.priced
  decide +kernel

private theorem pay48 : Sums.priced set48 3102371676677 3103562858761 175 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRRR : Sums.priced
    (set42 ∪ set48)
    2075484422289 3103562858761 375 :=
  Sums.merge pay42 pay48 (by decide) (by decide)

private theorem payLRR : Sums.priced
    (set36 ∪ (set42 ∪ set48))
    2073345327369 3103562858761 575 :=
  Sums.merge pay36 payLRRR (by decide) (by decide)

private theorem payLR : Sums.priced
    ((set24 ∪ set30) ∪ (set36 ∪ (set42 ∪ set48)))
    2011038941329 3103562858761 1000 :=
  Sums.merge payLRL payLRR (by decide) (by decide)

private theorem payL : Sums.priced
    (((set0 ∪ set6) ∪ (set12 ∪ set18)) ∪ ((set24 ∪ set30) ∪ (set36 ∪ (set42 ∪ set48))))
    405056717827 3103562858761 2850 :=
  Sums.merge payLL payLR (by decide) (by decide)

private theorem pay54 : Sums.priced set54 3103562858761 3106779889761 175 := by
  unfold Sums.priced
  decide +kernel

private theorem pay60 : Sums.priced set60 3106779889761 4896778813585 175 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLL : Sums.priced
    (set54 ∪ set60)
    3103562858761 4896778813585 350 :=
  Sums.merge pay54 pay60 (by decide) (by decide)

private theorem pay66 : Sums.priced set66 4896778813585 4898657861651 240 := by
  unfold Sums.priced
  decide +kernel

private theorem pay72 : Sums.priced set72 4898657861651 4898657861676 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLR : Sums.priced
    (set66 ∪ set72)
    4896778813585 4898657861676 360 :=
  Sums.merge pay66 pay72 (by decide) (by decide)

private theorem payRL : Sums.priced
    ((set54 ∪ set60) ∪ (set66 ∪ set72))
    3103562858761 4898657861676 710 :=
  Sums.merge payRLL payRLR (by decide) (by decide)

private theorem pay78 : Sums.priced set78 4898657861676 4898657861766 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay84 : Sums.priced set84 4898657861766 4898657861808 110 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRL : Sums.priced
    (set78 ∪ set84)
    4898657861676 4898657861808 230 :=
  Sums.merge pay78 pay84 (by decide) (by decide)

private theorem pay90 : Sums.priced set90 4898657861808 4898657861922 110 := by
  unfold Sums.priced
  decide +kernel

private theorem pay96 : Sums.priced set96 4898657861922 4898670445062 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay102 : Sums.priced set102 4898670445062 4898670445575 200 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRRR : Sums.priced
    (set96 ∪ set102)
    4898657861922 4898670445575 350 :=
  Sums.merge pay96 pay102 (by decide) (by decide)

private theorem payRRR : Sums.priced
    (set90 ∪ (set96 ∪ set102))
    4898657861808 4898670445575 460 :=
  Sums.merge pay90 payRRRR (by decide) (by decide)

private theorem payRR : Sums.priced
    ((set78 ∪ set84) ∪ (set90 ∪ (set96 ∪ set102)))
    4898657861676 4898670445575 690 :=
  Sums.merge payRRL payRRR (by decide) (by decide)

private theorem payR : Sums.priced
    (((set54 ∪ set60) ∪ (set66 ∪ set72)) ∪ ((set78 ∪ set84) ∪ (set90 ∪ (set96 ∪ set102))))
    3103562858761 4898670445575 1400 :=
  Sums.merge payRL payRR (by decide) (by decide)

private theorem payRoot : Sums.priced
    ((((set0 ∪ set6) ∪ (set12 ∪ set18)) ∪ ((set24 ∪ set30) ∪ (set36 ∪ (set42 ∪ set48)))) ∪
   (((set54 ∪ set60) ∪ (set66 ∪ set72)) ∪ ((set78 ∪ set84) ∪ (set90 ∪ (set96 ∪
   set102)))))
    405056717827 4898670445575 4250 :=
  Sums.merge payL payR (by decide) (by decide)

/-- Sum of the checked orbit prices for this ledger. -/
theorem total_price : actualPrice 5 slate = 1028500 := by
  exact Sums.finish (s := 5) (k := 1028500) payRoot (by decide)

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone25
