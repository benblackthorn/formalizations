module

public import Cyc22SquareTideZone34Ledger
public import Cyc22TideSums

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34

private theorem pay0 : Sums.priced set0 395598472008 396403778376 450 := by
  unfold Sums.priced
  decide +kernel

private theorem pay6 : Sums.priced set6 396403778376 396655436616 550 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLLL : Sums.priced
    (set0 ∪ set6)
    395598472008 396655436616 1000 :=
  Sums.merge pay0 pay6 (by decide) (by decide)

private theorem pay12 : Sums.priced set12 396655436616 400178744076 400 := by
  unfold Sums.priced
  decide +kernel

private theorem pay18 : Sums.priced set18 400178744076 455899979866 300 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLLR : Sums.priced
    (set12 ∪ set18)
    396655436616 455899979866 700 :=
  Sums.merge pay12 pay18 (by decide) (by decide)

private theorem payLLL : Sums.priced
    ((set0 ∪ set6) ∪ (set12 ∪ set18))
    395598472008 455899979866 1700 :=
  Sums.merge payLLLL payLLLR (by decide) (by decide)

private theorem pay24 : Sums.priced set24 455899979866 456688601496 500 := by
  unfold Sums.priced
  decide +kernel

private theorem pay30 : Sums.priced set30 456688601496 461243616012 300 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLRL : Sums.priced
    (set24 ∪ set30)
    455899979866 461243616012 800 :=
  Sums.merge pay24 pay30 (by decide) (by decide)

private theorem pay36 : Sums.priced set36 461243616012 2062595328240 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay42 : Sums.priced set42 2062595328240 2062595329122 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay48 : Sums.priced set48 2062595329122 2063098644840 175 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLRRR : Sums.priced
    (set42 ∪ set48)
    2062595328240 2063098644840 325 :=
  Sums.merge pay42 pay48 (by decide) (by decide)

private theorem payLLRR : Sums.priced
    (set36 ∪ (set42 ∪ set48))
    461243616012 2063098644840 625 :=
  Sums.merge pay36 payLLRRR (by decide) (by decide)

private theorem payLLR : Sums.priced
    ((set24 ∪ set30) ∪ (set36 ∪ (set42 ∪ set48)))
    455899979866 2063098644840 1425 :=
  Sums.merge payLLRL payLLRR (by decide) (by decide)

private theorem payLL : Sums.priced
    (((set0 ∪ set6) ∪ (set12 ∪ set18)) ∪ ((set24 ∪ set30) ∪ (set36 ∪ (set42 ∪ set48))))
    395598472008 2063098644840 3125 :=
  Sums.merge payLLL payLLR (by decide) (by decide)

private theorem pay54 : Sums.priced set54 2063098644840 2063098645602 175 := by
  unfold Sums.priced
  decide +kernel

private theorem pay60 : Sums.priced set60 2063098645602 2063299971432 175 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRLL : Sums.priced
    (set54 ∪ set60)
    2063098644840 2063299971432 350 :=
  Sums.merge pay54 pay60 (by decide) (by decide)

private theorem pay66 : Sums.priced set66 2063299971432 2063299972242 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay72 : Sums.priced set72 2063299972242 2064155609328 225 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRLR : Sums.priced
    (set66 ∪ set72)
    2063299971432 2064155609328 375 :=
  Sums.merge pay66 pay72 (by decide) (by decide)

private theorem payLRL : Sums.priced
    ((set54 ∪ set60) ∪ (set66 ∪ set72))
    2063098644840 2064155609328 725 :=
  Sums.merge payLRLL payLRLR (by decide) (by decide)

private theorem pay78 : Sums.priced set78 2064155609328 2064155610210 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay84 : Sums.priced set84 2064155610210 2064356844225 200 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRRL : Sums.priced
    (set78 ∪ set84)
    2064155609328 2064356844225 350 :=
  Sums.merge pay78 pay84 (by decide) (by decide)

private theorem pay90 : Sums.priced set90 2064356844225 2064356936088 250 := by
  unfold Sums.priced
  decide +kernel

private theorem pay96 : Sums.priced set96 2064356936088 2064356936850 175 := by
  unfold Sums.priced
  decide +kernel

private theorem pay102 : Sums.priced set102 2064356936850 2066294704368 225 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRRRR : Sums.priced
    (set96 ∪ set102)
    2064356936088 2066294704368 400 :=
  Sums.merge pay96 pay102 (by decide) (by decide)

private theorem payLRRR : Sums.priced
    (set90 ∪ (set96 ∪ set102))
    2064356844225 2066294704368 650 :=
  Sums.merge pay90 payLRRRR (by decide) (by decide)

private theorem payLRR : Sums.priced
    ((set78 ∪ set84) ∪ (set90 ∪ (set96 ∪ set102)))
    2064155609328 2066294704368 1000 :=
  Sums.merge payLRRL payLRRR (by decide) (by decide)

private theorem payLR : Sums.priced
    (((set54 ∪ set60) ∪ (set66 ∪ set72)) ∪ ((set78 ∪ set84) ∪ (set90 ∪ (set96 ∪ set102))))
    2063098644840 2066294704368 1725 :=
  Sums.merge payLRL payLRR (by decide) (by decide)

private theorem payL : Sums.priced
    ((((set0 ∪ set6) ∪ (set12 ∪ set18)) ∪ ((set24 ∪ set30) ∪ (set36 ∪ (set42 ∪ set48)))) ∪
   (((set54 ∪ set60) ∪ (set66 ∪ set72)) ∪ ((set78 ∪ set84) ∪ (set90 ∪ (set96 ∪
   set102)))))
    395598472008 2066294704368 4850 :=
  Sums.merge payLL payLR (by decide) (by decide)

private theorem pay108 : Sums.priced set108 2066294704368 2066294705250 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay114 : Sums.priced set114 2066294705250 2066496031080 175 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLLL : Sums.priced
    (set108 ∪ set114)
    2066294704368 2066496031080 325 :=
  Sums.merge pay108 pay114 (by decide) (by decide)

private theorem pay120 : Sums.priced set120 2066496031080 2066496031890 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay126 : Sums.priced set126 2066496031890 3093387479280 225 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLLR : Sums.priced
    (set120 ∪ set126)
    2066496031080 3093387479280 375 :=
  Sums.merge pay120 pay126 (by decide) (by decide)

private theorem payRLL : Sums.priced
    ((set108 ∪ set114) ∪ (set120 ∪ set126))
    2066294704368 3093387479280 700 :=
  Sums.merge payRLLL payRLLR (by decide) (by decide)

private theorem pay132 : Sums.priced set132 3093387479280 3093387480162 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay138 : Sums.priced set138 3093387480162 3093643240610 300 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLRL : Sums.priced
    (set132 ∪ set138)
    3093387479280 3093643240610 450 :=
  Sums.merge pay132 pay138 (by decide) (by decide)

private theorem pay144 : Sums.priced set144 3093643240610 3093890795880 425 := by
  unfold Sums.priced
  decide +kernel

private theorem pay150 : Sums.priced set150 3093890795880 3093890796690 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay156 : Sums.priced set156 3093890796690 3094092122724 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLRRR : Sums.priced
    (set150 ∪ set156)
    3093890795880 3094092122724 300 :=
  Sums.merge pay150 pay156 (by decide) (by decide)

private theorem payRLRR : Sums.priced
    (set144 ∪ (set150 ∪ set156))
    3093643240610 3094092122724 725 :=
  Sums.merge pay144 payRLRRR (by decide) (by decide)

private theorem payRLR : Sums.priced
    ((set132 ∪ set138) ∪ (set144 ∪ (set150 ∪ set156)))
    3093387479280 3094092122724 1175 :=
  Sums.merge payRLRL payRLRR (by decide) (by decide)

private theorem payRL : Sums.priced
    (((set108 ∪ set114) ∪ (set120 ∪ set126)) ∪ ((set132 ∪ set138) ∪ (set144 ∪ (set150 ∪
   set156))))
    2066294704368 3094092122724 1875 :=
  Sums.merge payRLL payRLR (by decide) (by decide)

private theorem pay162 : Sums.priced set162 3094092122724 3094092123402 175 := by
  unfold Sums.priced
  decide +kernel

private theorem pay168 : Sums.priced set168 3094092123402 3094947760488 225 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRLL : Sums.priced
    (set162 ∪ set168)
    3094092122724 3094947760488 400 :=
  Sums.merge pay162 pay168 (by decide) (by decide)

private theorem pay174 : Sums.priced set174 3094947760488 3094947761298 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay180 : Sums.priced set180 3094947761298 3095652403812 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRLR : Sums.priced
    (set174 ∪ set180)
    3094947760488 3095652403812 300 :=
  Sums.merge pay174 pay180 (by decide) (by decide)

private theorem payRRL : Sums.priced
    ((set162 ∪ set168) ∪ (set174 ∪ set180))
    3094092122724 3095652403812 700 :=
  Sums.merge payRRLL payRRLR (by decide) (by decide)

private theorem pay186 : Sums.priced set186 3095652403812 3095652404742 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay192 : Sums.priced set192 3095652404742 3097086855828 175 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRRL : Sums.priced
    (set186 ∪ set192)
    3095652403812 3097086855828 325 :=
  Sums.merge pay186 pay192 (by decide) (by decide)

private theorem pay198 : Sums.priced set198 3097086855828 3097791406530 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay204 : Sums.priced set204 3097791406530 3097791499020 175 := by
  unfold Sums.priced
  decide +kernel

private theorem pay210 : Sums.priced set210 3097791499020 3097791499783 125 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRRRR : Sums.priced
    (set204 ∪ set210)
    3097791406530 3097791499783 300 :=
  Sums.merge pay204 pay210 (by decide) (by decide)

private theorem payRRRR : Sums.priced
    (set198 ∪ (set204 ∪ set210))
    3097086855828 3097791499783 450 :=
  Sums.merge pay198 payRRRRR (by decide) (by decide)

private theorem payRRR : Sums.priced
    ((set186 ∪ set192) ∪ (set198 ∪ (set204 ∪ set210)))
    3095652403812 3097791499783 775 :=
  Sums.merge payRRRL payRRRR (by decide) (by decide)

private theorem payRR : Sums.priced
    (((set162 ∪ set168) ∪ (set174 ∪ set180)) ∪ ((set186 ∪ set192) ∪ (set198 ∪ (set204 ∪
   set210))))
    3094092122724 3097791499783 1475 :=
  Sums.merge payRRL payRRR (by decide) (by decide)

private theorem payR : Sums.priced
    ((((set108 ∪ set114) ∪ (set120 ∪ set126)) ∪ ((set132 ∪ set138) ∪ (set144 ∪ (set150 ∪
   set156)))) ∪ (((set162 ∪ set168) ∪ (set174 ∪ set180)) ∪ ((set186 ∪ set192) ∪ (set198 ∪
   (set204 ∪ set210)))))
    2066294704368 3097791499783 3350 :=
  Sums.merge payRL payRR (by decide) (by decide)

private theorem payRoot : Sums.priced
    (((((set0 ∪ set6) ∪ (set12 ∪ set18)) ∪ ((set24 ∪ set30) ∪ (set36 ∪ (set42 ∪ set48))))
   ∪ (((set54 ∪ set60) ∪ (set66 ∪ set72)) ∪ ((set78 ∪ set84) ∪ (set90 ∪ (set96 ∪
   set102))))) ∪ ((((set108 ∪ set114) ∪ (set120 ∪ set126)) ∪ ((set132 ∪ set138) ∪ (set144
   ∪ (set150 ∪ set156)))) ∪ (((set162 ∪ set168) ∪ (set174 ∪ set180)) ∪ ((set186 ∪ set192)
   ∪ (set198 ∪ (set204 ∪ set210))))))
    395598472008 3097791499783 8200 :=
  Sums.merge payL payR (by decide) (by decide)

/-- Sum of the checked orbit prices for this ledger. -/
theorem total_price : actualPrice 4 slate = 3968800 := by
  exact Sums.finish (s := 4) (k := 3968800) payRoot (by decide)

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone34
