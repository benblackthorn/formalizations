module

public import Cyc22SquareTideZone45Ledger
public import Cyc22TideSums

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45

private theorem pay0 : Sums.priced set0 404523938753 404524336654 550 := by
  unfold Sums.priced
  decide +kernel

private theorem pay6 : Sums.priced set6 404524336654 405057013255 500 := by
  unfold Sums.priced
  decide +kernel

private theorem pay12 : Sums.priced set12 405057013255 405434500615 300 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLLLLR : Sums.priced
    (set6 ∪ set12)
    404524336654 405434500615 800 :=
  Sums.merge pay6 pay12 (by decide) (by decide)

private theorem payLLLLL : Sums.priced
    (set0 ∪ (set6 ∪ set12))
    404523938753 405434500615 1350 :=
  Sums.merge pay0 payLLLLLR (by decide) (by decide)

private theorem pay18 : Sums.priced set18 405434500615 407401629191 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay24 : Sums.priced set24 407401629191 407791699463 300 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLLLRL : Sums.priced
    (set18 ∪ set24)
    405434500615 407791699463 600 :=
  Sums.merge pay18 pay24 (by decide) (by decide)

private theorem pay30 : Sums.priced set30 407791699463 409540724231 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay36 : Sums.priced set36 409540724231 410421528071 300 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLLLRR : Sums.priced
    (set30 ∪ set36)
    407791699463 410421528071 600 :=
  Sums.merge pay30 pay36 (by decide) (by decide)

private theorem payLLLLR : Sums.priced
    ((set18 ∪ set24) ∪ (set30 ∪ set36))
    405434500615 410421528071 1200 :=
  Sums.merge payLLLLRL payLLLLRR (by decide) (by decide)

private theorem payLLLL : Sums.priced
    ((set0 ∪ (set6 ∪ set12)) ∪ ((set18 ∪ set24) ∪ (set30 ∪ set36)))
    404523938753 410421528071 2550 :=
  Sums.merge payLLLLL payLLLLR (by decide) (by decide)

private theorem pay42 : Sums.priced set42 410421528071 410861929991 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay48 : Sums.priced set48 410861929991 1890713044487 300 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLLRLL : Sums.priced
    (set42 ∪ set48)
    410421528071 1890713044487 600 :=
  Sums.merge pay42 pay48 (by decide) (by decide)

private theorem pay54 : Sums.priced set54 1890713044487 1891900032519 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay60 : Sums.priced set60 1891900032519 1893485479431 300 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLLRLR : Sums.priced
    (set54 ∪ set60)
    1890713044487 1893485479431 600 :=
  Sums.merge pay54 pay60 (by decide) (by decide)

private theorem payLLLRL : Sums.priced
    ((set42 ∪ set48) ∪ (set54 ∪ set60))
    410421528071 1893485479431 1200 :=
  Sums.merge payLLLRLL payLLLRLR (by decide) (by decide)

private theorem pay66 : Sums.priced set66 1893485479431 1894311757319 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay72 : Sums.priced set72 1894311757319 1894412022640 550 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLLRRL : Sums.priced
    (set66 ∪ set72)
    1893485479431 1894412022640 850 :=
  Sums.merge pay66 pay72 (by decide) (by decide)

private theorem pay78 : Sums.priced set78 1894412022640 1894412419971 600 := by
  unfold Sums.priced
  decide +kernel

private theorem pay84 : Sums.priced set84 1894412419971 1895096092167 500 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLLRRR : Sums.priced
    (set78 ∪ set84)
    1894412022640 1895096092167 1100 :=
  Sums.merge pay78 pay84 (by decide) (by decide)

private theorem payLLLRR : Sums.priced
    ((set66 ∪ set72) ∪ (set78 ∪ set84))
    1893485479431 1895096092167 1950 :=
  Sums.merge payLLLRRL payLLLRRR (by decide) (by decide)

private theorem payLLLR : Sums.priced
    (((set42 ∪ set48) ∪ (set54 ∪ set60)) ∪ ((set66 ∪ set72) ∪ (set78 ∪ set84)))
    410421528071 1895096092167 3150 :=
  Sums.merge payLLLRL payLLLRR (by decide) (by decide)

private theorem payLLL : Sums.priced
    (((set0 ∪ (set6 ∪ set12)) ∪ ((set18 ∪ set24) ∪ (set30 ∪ set36))) ∪ (((set42 ∪ set48) ∪
   (set54 ∪ set60)) ∪ ((set66 ∪ set72) ∪ (set78 ∪ set84))))
    404523938753 1895096092167 5700 :=
  Sums.merge payLLLL payLLLR (by decide) (by decide)

private theorem pay90 : Sums.priced set90 1895096092167 1895863649799 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay96 : Sums.priced set96 1895863649799 1896668956167 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay102 : Sums.priced set102 1896668956167 1897390376455 300 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLRLLR : Sums.priced
    (set96 ∪ set102)
    1895863649799 1897390376455 600 :=
  Sums.merge pay96 pay102 (by decide) (by decide)

private theorem payLLRLL : Sums.priced
    (set90 ∪ (set96 ∪ set102))
    1895096092167 1897390376455 900 :=
  Sums.merge pay90 payLLRLLR (by decide) (by decide)

private theorem pay108 : Sums.priced set108 1897390376455 2011500611079 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay114 : Sums.priced set114 2011500611079 2012792058817 300 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLRLRL : Sums.priced
    (set108 ∪ set114)
    1897390376455 2012792058817 600 :=
  Sums.merge pay108 pay114 (by decide) (by decide)

private theorem pay120 : Sums.priced set120 2012792058817 2013719397895 500 := by
  unfold Sums.priced
  decide +kernel

private theorem pay126 : Sums.priced set126 2013719397895 2014109468167 300 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLRLRR : Sums.priced
    (set120 ∪ set126)
    2012792058817 2014109468167 800 :=
  Sums.merge pay120 pay126 (by decide) (by decide)

private theorem payLLRLR : Sums.priced
    ((set108 ∪ set114) ∪ (set120 ∪ set126))
    1897390376455 2014109468167 1400 :=
  Sums.merge payLLRLRL payLLRLRR (by decide) (by decide)

private theorem payLLRL : Sums.priced
    ((set90 ∪ (set96 ∪ set102)) ∪ ((set108 ∪ set114) ∪ (set120 ∪ set126)))
    1895096092167 2014109468167 2300 :=
  Sums.merge payLLRLL payLLRLR (by decide) (by decide)

private theorem pay132 : Sums.priced set132 2014109468167 2015355176455 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay138 : Sums.priced set138 2015355176455 2016122734087 300 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLRRLL : Sums.priced
    (set132 ∪ set138)
    2014109468167 2016122734087 600 :=
  Sums.merge pay132 pay138 (by decide) (by decide)

private theorem pay144 : Sums.priced set144 2016122734087 2017116784135 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay150 : Sums.priced set150 2017116784135 2018433795591 300 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLRRLR : Sums.priced
    (set144 ∪ set150)
    2016122734087 2018433795591 600 :=
  Sums.merge pay144 pay150 (by decide) (by decide)

private theorem payLLRRL : Sums.priced
    ((set132 ∪ set138) ∪ (set144 ∪ set150))
    2014109468167 2018433795591 1200 :=
  Sums.merge payLLRRLL payLLRRLR (by decide) (by decide)

private theorem pay156 : Sums.priced set156 2018433795591 2071680484871 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay162 : Sums.priced set162 2071680484871 2072288658021 225 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLRRRL : Sums.priced
    (set156 ∪ set162)
    2018433795591 2072288658021 525 :=
  Sums.merge pay156 pay162 (by decide) (by decide)

private theorem pay168 : Sums.priced set168 2072288658021 2072288658951 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay174 : Sums.priced set174 2072288658951 2072288903949 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payLLRRRR : Sums.priced
    (set168 ∪ set174)
    2072288658021 2072288903949 300 :=
  Sums.merge pay168 pay174 (by decide) (by decide)

private theorem payLLRRR : Sums.priced
    ((set156 ∪ set162) ∪ (set168 ∪ set174))
    2018433795591 2072288903949 825 :=
  Sums.merge payLLRRRL payLLRRRR (by decide) (by decide)

private theorem payLLRR : Sums.priced
    (((set132 ∪ set138) ∪ (set144 ∪ set150)) ∪ ((set156 ∪ set162) ∪ (set168 ∪ set174)))
    2014109468167 2072288903949 2025 :=
  Sums.merge payLLRRL payLLRRR (by decide) (by decide)

private theorem payLLR : Sums.priced
    (((set90 ∪ (set96 ∪ set102)) ∪ ((set108 ∪ set114) ∪ (set120 ∪ set126))) ∪ (((set132 ∪
   set138) ∪ (set144 ∪ set150)) ∪ ((set156 ∪ set162) ∪ (set168 ∪ set174))))
    1895096092167 2072288903949 4325 :=
  Sums.merge payLLRL payLLRR (by decide) (by decide)

private theorem payLL : Sums.priced
    ((((set0 ∪ (set6 ∪ set12)) ∪ ((set18 ∪ set24) ∪ (set30 ∪ set36))) ∪ (((set42 ∪ set48)
   ∪ (set54 ∪ set60)) ∪ ((set66 ∪ set72) ∪ (set78 ∪ set84)))) ∪ (((set90 ∪ (set96 ∪
   set102)) ∪ ((set108 ∪ set114) ∪ (set120 ∪ set126))) ∪ (((set132 ∪ set138) ∪ (set144 ∪
   set150)) ∪ ((set156 ∪ set162) ∪ (set168 ∪ set174)))))
    404523938753 2072288903949 10025 :=
  Sums.merge payLLL payLLR (by decide) (by decide)

private theorem pay180 : Sums.priced set180 2072288903949 2072569922197 175 := by
  unfold Sums.priced
  decide +kernel

private theorem pay186 : Sums.priced set186 2072569922197 2073345622425 250 := by
  unfold Sums.priced
  decide +kernel

private theorem pay192 : Sums.priced set192 2073345622425 2073345623307 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRLLLR : Sums.priced
    (set186 ∪ set192)
    2072569922197 2073345623307 400 :=
  Sums.merge pay186 pay192 (by decide) (by decide)

private theorem payLRLLL : Sums.priced
    (set180 ∪ (set186 ∪ set192))
    2072288903949 2073345623307 575 :=
  Sums.merge pay180 payLRLLLR (by decide) (by decide)

private theorem pay198 : Sums.priced set198 2073345623307 2073345868437 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay204 : Sums.priced set204 2073345868437 2073848938737 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRLLRL : Sums.priced
    (set198 ∪ set204)
    2073345623307 2073848938737 300 :=
  Sums.merge pay198 pay204 (by decide) (by decide)

private theorem pay210 : Sums.priced set210 2073848938737 2073848939619 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay216 : Sums.priced set216 2073848939619 2073849184665 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRLLRR : Sums.priced
    (set210 ∪ set216)
    2073848938737 2073849184665 300 :=
  Sums.merge pay210 pay216 (by decide) (by decide)

private theorem payLRLLR : Sums.priced
    ((set198 ∪ set204) ∪ (set210 ∪ set216))
    2073345623307 2073849184665 600 :=
  Sums.merge payLRLLRL payLRLLRR (by decide) (by decide)

private theorem payLRLL : Sums.priced
    ((set180 ∪ (set186 ∪ set192)) ∪ ((set198 ∪ set204) ∪ (set210 ∪ set216)))
    2072288903949 2073849184665 1175 :=
  Sums.merge payLRLLL payLRLLR (by decide) (by decide)

private theorem pay222 : Sums.priced set222 2073849184665 2073849185547 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay228 : Sums.priced set228 2073849185547 2074050265329 250 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRLRLL : Sums.priced
    (set222 ∪ set228)
    2073849184665 2074050265329 400 :=
  Sums.merge pay222 pay228 (by decide) (by decide)

private theorem pay234 : Sums.priced set234 2074050265329 2074050266211 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay240 : Sums.priced set240 2074050266211 2074050511257 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRLRLR : Sums.priced
    (set234 ∪ set240)
    2074050265329 2074050511257 300 :=
  Sums.merge pay234 pay240 (by decide) (by decide)

private theorem payLRLRL : Sums.priced
    ((set222 ∪ set228) ∪ (set234 ∪ set240))
    2073849184665 2074050511257 700 :=
  Sums.merge payLRLRLL payLRLRLR (by decide) (by decide)

private theorem pay246 : Sums.priced set246 2074050511257 2074050512139 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay252 : Sums.priced set252 2074050512139 2075484717297 250 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRLRRL : Sums.priced
    (set246 ∪ set252)
    2074050511257 2075484717297 400 :=
  Sums.merge pay246 pay252 (by decide) (by decide)

private theorem pay258 : Sums.priced set258 2075484717297 2075484718179 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay264 : Sums.priced set264 2075484718179 2075484963225 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRLRRR : Sums.priced
    (set258 ∪ set264)
    2075484717297 2075484963225 300 :=
  Sums.merge pay258 pay264 (by decide) (by decide)

private theorem payLRLRR : Sums.priced
    ((set246 ∪ set252) ∪ (set258 ∪ set264))
    2074050511257 2075484963225 700 :=
  Sums.merge payLRLRRL payLRLRRR (by decide) (by decide)

private theorem payLRLR : Sums.priced
    (((set222 ∪ set228) ∪ (set234 ∪ set240)) ∪ ((set246 ∪ set252) ∪ (set258 ∪ set264)))
    2073849184665 2075484963225 1400 :=
  Sums.merge payLRLRL payLRLRR (by decide) (by decide)

private theorem payLRL : Sums.priced
    (((set180 ∪ (set186 ∪ set192)) ∪ ((set198 ∪ set204) ∪ (set210 ∪ set216))) ∪ (((set222
   ∪ set228) ∪ (set234 ∪ set240)) ∪ ((set246 ∪ set252) ∪ (set258 ∪ set264))))
    2072288903949 2075484963225 2575 :=
  Sums.merge payLRLL payLRLR (by decide) (by decide)

private theorem pay270 : Sums.priced set270 2075484963225 2075484964107 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay276 : Sums.priced set276 2075484964107 2075988034197 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRRLLL : Sums.priced
    (set270 ∪ set276)
    2075484963225 2075988034197 300 :=
  Sums.merge pay270 pay276 (by decide) (by decide)

private theorem pay282 : Sums.priced set282 2075988034197 2075988279537 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay288 : Sums.priced set288 2075988279537 2075988280419 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRRLLR : Sums.priced
    (set282 ∪ set288)
    2075988034197 2075988280419 300 :=
  Sums.merge pay282 pay288 (by decide) (by decide)

private theorem payLRRLL : Sums.priced
    ((set270 ∪ set276) ∪ (set282 ∪ set288))
    2075484963225 2075988280419 600 :=
  Sums.merge payLRRLLL payLRRLLR (by decide) (by decide)

private theorem pay294 : Sums.priced set294 2075988280419 2076189360537 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay300 : Sums.priced set300 2076189360537 2076189361419 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRRLRL : Sums.priced
    (set294 ∪ set300)
    2075988280419 2076189361419 300 :=
  Sums.merge pay294 pay300 (by decide) (by decide)

private theorem pay306 : Sums.priced set306 2076189361419 2076189606549 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay312 : Sums.priced set312 2076189606549 2076239693319 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRRLRR : Sums.priced
    (set306 ∪ set312)
    2076189361419 2076239693319 300 :=
  Sums.merge pay306 pay312 (by decide) (by decide)

private theorem payLRRLR : Sums.priced
    ((set294 ∪ set300) ∪ (set306 ∪ set312))
    2075988280419 2076239693319 600 :=
  Sums.merge payLRRLRL payLRRLRR (by decide) (by decide)

private theorem payLRRL : Sums.priced
    (((set270 ∪ set276) ∪ (set282 ∪ set288)) ∪ ((set294 ∪ set300) ∪ (set306 ∪ set312)))
    2075484963225 2076239693319 1200 :=
  Sums.merge payLRRLL payLRRLR (by decide) (by decide)

private theorem pay318 : Sums.priced set318 2076239693319 2077044998805 200 := by
  unfold Sums.priced
  decide +kernel

private theorem pay324 : Sums.priced set324 2077044998805 2077045244145 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRRRLL : Sums.priced
    (set318 ∪ set324)
    2076239693319 2077045244145 350 :=
  Sums.merge pay318 pay324 (by decide) (by decide)

private theorem pay330 : Sums.priced set330 2077045244145 2077045245027 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay336 : Sums.priced set336 2077045245027 2077246325145 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRRRLR : Sums.priced
    (set330 ∪ set336)
    2077045244145 2077246325145 300 :=
  Sums.merge pay330 pay336 (by decide) (by decide)

private theorem payLRRRL : Sums.priced
    ((set318 ∪ set324) ∪ (set330 ∪ set336))
    2076239693319 2077246325145 650 :=
  Sums.merge payLRRRLL payLRRRLR (by decide) (by decide)

private theorem pay342 : Sums.priced set342 2077246325145 2077246325907 175 := by
  unfold Sums.priced
  decide +kernel

private theorem pay348 : Sums.priced set348 2077246325907 2077246570905 175 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRRRRL : Sums.priced
    (set342 ∪ set348)
    2077246325145 2077246570905 350 :=
  Sums.merge pay342 pay348 (by decide) (by decide)

private theorem pay354 : Sums.priced set354 2077246570905 2077246571619 200 := by
  unfold Sums.priced
  decide +kernel

private theorem pay360 : Sums.priced set360 2077246571619 3101952542215 200 := by
  unfold Sums.priced
  decide +kernel

private theorem payLRRRRR : Sums.priced
    (set354 ∪ set360)
    2077246570905 3101952542215 400 :=
  Sums.merge pay354 pay360 (by decide) (by decide)

private theorem payLRRRR : Sums.priced
    ((set342 ∪ set348) ∪ (set354 ∪ set360))
    2077246325145 3101952542215 750 :=
  Sums.merge payLRRRRL payLRRRRR (by decide) (by decide)

private theorem payLRRR : Sums.priced
    (((set318 ∪ set324) ∪ (set330 ∪ set336)) ∪ ((set342 ∪ set348) ∪ (set354 ∪ set360)))
    2076239693319 3101952542215 1400 :=
  Sums.merge payLRRRL payLRRRR (by decide) (by decide)

private theorem payLRR : Sums.priced
    ((((set270 ∪ set276) ∪ (set282 ∪ set288)) ∪ ((set294 ∪ set300) ∪ (set306 ∪ set312))) ∪
   (((set318 ∪ set324) ∪ (set330 ∪ set336)) ∪ ((set342 ∪ set348) ∪ (set354 ∪ set360))))
    2075484963225 3101952542215 2600 :=
  Sums.merge payLRRL payLRRR (by decide) (by decide)

private theorem payLR : Sums.priced
    ((((set180 ∪ (set186 ∪ set192)) ∪ ((set198 ∪ set204) ∪ (set210 ∪ set216))) ∪ (((set222
   ∪ set228) ∪ (set234 ∪ set240)) ∪ ((set246 ∪ set252) ∪ (set258 ∪ set264)))) ∪
   ((((set270 ∪ set276) ∪ (set282 ∪ set288)) ∪ ((set294 ∪ set300) ∪ (set306 ∪ set312))) ∪
   (((set318 ∪ set324) ∪ (set330 ∪ set336)) ∪ ((set342 ∪ set348) ∪ (set354 ∪ set360)))))
    2072288903949 3101952542215 5175 :=
  Sums.merge payLRL payLRR (by decide) (by decide)

private theorem payL : Sums.priced
    (((((set0 ∪ (set6 ∪ set12)) ∪ ((set18 ∪ set24) ∪ (set30 ∪ set36))) ∪ (((set42 ∪ set48)
   ∪ (set54 ∪ set60)) ∪ ((set66 ∪ set72) ∪ (set78 ∪ set84)))) ∪ (((set90 ∪ (set96 ∪
   set102)) ∪ ((set108 ∪ set114) ∪ (set120 ∪ set126))) ∪ (((set132 ∪ set138) ∪ (set144 ∪
   set150)) ∪ ((set156 ∪ set162) ∪ (set168 ∪ set174))))) ∪ ((((set180 ∪ (set186 ∪
   set192)) ∪ ((set198 ∪ set204) ∪ (set210 ∪ set216))) ∪ (((set222 ∪ set228) ∪ (set234 ∪
   set240)) ∪ ((set246 ∪ set252) ∪ (set258 ∪ set264)))) ∪ ((((set270 ∪ set276) ∪ (set282
   ∪ set288)) ∪ ((set294 ∪ set300) ∪ (set306 ∪ set312))) ∪ (((set318 ∪ set324) ∪ (set330
   ∪ set336)) ∪ ((set342 ∪ set348) ∪ (set354 ∪ set360))))))
    404523938753 3101952542215 15200 :=
  Sums.merge payLL payLR (by decide) (by decide)

private theorem pay366 : Sums.priced set366 3101952542215 3103080808689 300 := by
  unfold Sums.priced
  decide +kernel

private theorem pay372 : Sums.priced set372 3103080808689 3103080809571 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay378 : Sums.priced set378 3103080809571 3103081054617 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLLLLR : Sums.priced
    (set372 ∪ set378)
    3103080808689 3103081054617 300 :=
  Sums.merge pay372 pay378 (by decide) (by decide)

private theorem payRLLLL : Sums.priced
    (set366 ∪ (set372 ∪ set378))
    3101952542215 3103081054617 600 :=
  Sums.merge pay366 payRLLLLR (by decide) (by decide)

private theorem pay384 : Sums.priced set384 3103081054617 3103081055499 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay390 : Sums.priced set390 3103081055499 3103714149895 250 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLLLRL : Sums.priced
    (set384 ∪ set390)
    3103081054617 3103714149895 400 :=
  Sums.merge pay384 pay390 (by decide) (by decide)

private theorem pay396 : Sums.priced set396 3103714149895 3104137773717 200 := by
  unfold Sums.priced
  decide +kernel

private theorem pay402 : Sums.priced set402 3104137773717 3104138019057 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLLLRR : Sums.priced
    (set396 ∪ set402)
    3103714149895 3104138019057 350 :=
  Sums.merge pay396 pay402 (by decide) (by decide)

private theorem payRLLLR : Sums.priced
    ((set384 ∪ set390) ∪ (set396 ∪ set402))
    3103081054617 3104138019057 750 :=
  Sums.merge payRLLLRL payRLLLRR (by decide) (by decide)

private theorem payRLLL : Sums.priced
    ((set366 ∪ (set372 ∪ set378)) ∪ ((set384 ∪ set390) ∪ (set396 ∪ set402)))
    3101952542215 3104138019057 1350 :=
  Sums.merge payRLLLL payRLLLR (by decide) (by decide)

private theorem pay408 : Sums.priced set408 3104138019057 3104138019939 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay414 : Sums.priced set414 3104138019939 3104641089897 175 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLLRLL : Sums.priced
    (set408 ∪ set414)
    3104138019057 3104641089897 325 :=
  Sums.merge pay408 pay414 (by decide) (by decide)

private theorem pay420 : Sums.priced set420 3104641089897 3104641090707 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay426 : Sums.priced set426 3104641090707 3104641335909 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLLRLR : Sums.priced
    (set420 ∪ set426)
    3104641089897 3104641335909 300 :=
  Sums.merge pay420 pay426 (by decide) (by decide)

private theorem payRLLRL : Sums.priced
    ((set408 ∪ set414) ∪ (set420 ∪ set426))
    3104138019057 3104641335909 625 :=
  Sums.merge payRLLRLL payRLLRLR (by decide) (by decide)

private theorem pay432 : Sums.priced set432 3104641335909 3104641336839 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay438 : Sums.priced set438 3104641336839 3104842416789 175 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLLRRL : Sums.priced
    (set432 ∪ set438)
    3104641335909 3104842416789 325 :=
  Sums.merge pay432 pay438 (by decide) (by decide)

private theorem pay444 : Sums.priced set444 3104842416789 3104842662129 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay450 : Sums.priced set450 3104842662129 3104842663011 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLLRRR : Sums.priced
    (set444 ∪ set450)
    3104842416789 3104842663011 300 :=
  Sums.merge pay444 pay450 (by decide) (by decide)

private theorem payRLLRR : Sums.priced
    ((set432 ∪ set438) ∪ (set444 ∪ set450))
    3104641335909 3104842663011 625 :=
  Sums.merge payRLLRRL payRLLRRR (by decide) (by decide)

private theorem payRLLR : Sums.priced
    (((set408 ∪ set414) ∪ (set420 ∪ set426)) ∪ ((set432 ∪ set438) ∪ (set444 ∪ set450)))
    3104138019057 3104842663011 1250 :=
  Sums.merge payRLLRL payRLLRR (by decide) (by decide)

private theorem payRLL : Sums.priced
    (((set366 ∪ (set372 ∪ set378)) ∪ ((set384 ∪ set390) ∪ (set396 ∪ set402))) ∪ (((set408
   ∪ set414) ∪ (set420 ∪ set426)) ∪ ((set432 ∪ set438) ∪ (set444 ∪ set450))))
    3101952542215 3104842663011 2600 :=
  Sums.merge payRLLL payRLLR (by decide) (by decide)

private theorem pay456 : Sums.priced set456 3104842663011 3105492534791 200 := by
  unfold Sums.priced
  decide +kernel

private theorem pay462 : Sums.priced set462 3105492534791 3106276868457 275 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLRLLL : Sums.priced
    (set456 ∪ set462)
    3104842663011 3106276868457 475 :=
  Sums.merge pay456 pay462 (by decide) (by decide)

private theorem pay468 : Sums.priced set468 3106276868457 3106276869267 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay474 : Sums.priced set474 3106276869267 3106277114469 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLRLLR : Sums.priced
    (set468 ∪ set474)
    3106276868457 3106277114469 300 :=
  Sums.merge pay468 pay474 (by decide) (by decide)

private theorem payRLRLL : Sums.priced
    ((set456 ∪ set462) ∪ (set468 ∪ set474))
    3104842663011 3106277114469 775 :=
  Sums.merge payRLRLLL payRLRLLR (by decide) (by decide)

private theorem pay480 : Sums.priced set480 3106277114469 3106277115399 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay486 : Sums.priced set486 3106277115399 3106780185237 175 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLRLRL : Sums.priced
    (set480 ∪ set486)
    3106277114469 3106780185237 325 :=
  Sums.merge pay480 pay486 (by decide) (by decide)

private theorem pay492 : Sums.priced set492 3106780185237 3106780430577 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay498 : Sums.priced set498 3106780430577 3106780431459 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLRLRR : Sums.priced
    (set492 ∪ set498)
    3106780185237 3106780431459 300 :=
  Sums.merge pay492 pay498 (by decide) (by decide)

private theorem payRLRLR : Sums.priced
    ((set480 ∪ set486) ∪ (set492 ∪ set498))
    3106277114469 3106780431459 625 :=
  Sums.merge payRLRLRL payRLRLRR (by decide) (by decide)

private theorem payRLRL : Sums.priced
    (((set456 ∪ set462) ∪ (set468 ∪ set474)) ∪ ((set480 ∪ set486) ∪ (set492 ∪ set498)))
    3104842663011 3106780431459 1400 :=
  Sums.merge payRLRLL payRLRLR (by decide) (by decide)

private theorem pay504 : Sums.priced set504 3106780431459 3106981511577 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay510 : Sums.priced set510 3106981511577 3106981512459 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLRRLL : Sums.priced
    (set504 ∪ set510)
    3106780431459 3106981512459 300 :=
  Sums.merge pay504 pay510 (by decide) (by decide)

private theorem pay516 : Sums.priced set516 3106981512459 3106981757589 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay522 : Sums.priced set522 3106981757589 3107031844359 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLRRLR : Sums.priced
    (set516 ∪ set522)
    3106981512459 3107031844359 300 :=
  Sums.merge pay516 pay522 (by decide) (by decide)

private theorem payRLRRL : Sums.priced
    ((set504 ∪ set510) ∪ (set516 ∪ set522))
    3106780431459 3107031844359 600 :=
  Sums.merge payRLRRLL payRLRRLR (by decide) (by decide)

private theorem pay528 : Sums.priced set528 3107031844359 3107837149965 175 := by
  unfold Sums.priced
  decide +kernel

private theorem pay534 : Sums.priced set534 3107837149965 3107837395305 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLRRRL : Sums.priced
    (set528 ∪ set534)
    3107031844359 3107837395305 325 :=
  Sums.merge pay528 pay534 (by decide) (by decide)

private theorem pay540 : Sums.priced set540 3107837395305 3107837396115 150 := by
  unfold Sums.priced
  decide +kernel

private theorem pay546 : Sums.priced set546 3107837396115 3108541792826 150 := by
  unfold Sums.priced
  decide +kernel

private theorem payRLRRRR : Sums.priced
    (set540 ∪ set546)
    3107837395305 3108541792826 300 :=
  Sums.merge pay540 pay546 (by decide) (by decide)

private theorem payRLRRR : Sums.priced
    ((set528 ∪ set534) ∪ (set540 ∪ set546))
    3107031844359 3108541792826 625 :=
  Sums.merge payRLRRRL payRLRRRR (by decide) (by decide)

private theorem payRLRR : Sums.priced
    (((set504 ∪ set510) ∪ (set516 ∪ set522)) ∪ ((set528 ∪ set534) ∪ (set540 ∪ set546)))
    3106780431459 3108541792826 1225 :=
  Sums.merge payRLRRL payRLRRR (by decide) (by decide)

private theorem payRLR : Sums.priced
    ((((set456 ∪ set462) ∪ (set468 ∪ set474)) ∪ ((set480 ∪ set486) ∪ (set492 ∪ set498))) ∪
   (((set504 ∪ set510) ∪ (set516 ∪ set522)) ∪ ((set528 ∪ set534) ∪ (set540 ∪ set546))))
    3104842663011 3108541792826 2625 :=
  Sums.merge payRLRL payRLRR (by decide) (by decide)

private theorem payRL : Sums.priced
    ((((set366 ∪ (set372 ∪ set378)) ∪ ((set384 ∪ set390) ∪ (set396 ∪ set402))) ∪ (((set408
   ∪ set414) ∪ (set420 ∪ set426)) ∪ ((set432 ∪ set438) ∪ (set444 ∪ set450)))) ∪
   ((((set456 ∪ set462) ∪ (set468 ∪ set474)) ∪ ((set480 ∪ set486) ∪ (set492 ∪ set498))) ∪
   (((set504 ∪ set510) ∪ (set516 ∪ set522)) ∪ ((set528 ∪ set534) ∪ (set540 ∪ set546)))))
    3101952542215 3108541792826 5225 :=
  Sums.merge payRLL payRLR (by decide) (by decide)

private theorem pay552 : Sums.priced set552 3108541792826 3108541793547 175 := by
  unfold Sums.priced
  decide +kernel

private theorem pay558 : Sums.priced set558 3108541793547 3108542038437 175 := by
  unfold Sums.priced
  decide +kernel

private theorem pay564 : Sums.priced set564 3108542038437 3108542039187 200 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRLLLR : Sums.priced
    (set558 ∪ set564)
    3108541793547 3108542039187 375 :=
  Sums.merge pay558 pay564 (by decide) (by decide)

private theorem payRRLLL : Sums.priced
    (set552 ∪ (set558 ∪ set564))
    3108541792826 3108542039187 550 :=
  Sums.merge pay552 payRRLLLR (by decide) (by decide)

private theorem pay570 : Sums.priced set570 3108542039187 4897718633991 225 := by
  unfold Sums.priced
  decide +kernel

private theorem pay576 : Sums.priced set576 4897718633991 4898657759350 270 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRLLRL : Sums.priced
    (set570 ∪ set576)
    3108542039187 4898657759350 495 :=
  Sums.merge pay570 pay576 (by decide) (by decide)

private theorem pay582 : Sums.priced set582 4898657759350 4898657759539 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay588 : Sums.priced set588 4898657759539 4898657759960 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRLLRR : Sums.priced
    (set582 ∪ set588)
    4898657759350 4898657759960 240 :=
  Sums.merge pay582 pay588 (by decide) (by decide)

private theorem payRRLLR : Sums.priced
    ((set570 ∪ set576) ∪ (set582 ∪ set588))
    3108542039187 4898657759960 735 :=
  Sums.merge payRRLLRL payRRLLRR (by decide) (by decide)

private theorem payRRLL : Sums.priced
    ((set552 ∪ (set558 ∪ set564)) ∪ ((set570 ∪ set576) ∪ (set582 ∪ set588)))
    3108541792826 4898657759960 1285 :=
  Sums.merge payRRLLL payRRLLR (by decide) (by decide)

private theorem pay594 : Sums.priced set594 4898657759960 4898657760145 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay600 : Sums.priced set600 4898657760145 4898657760533 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRLRLL : Sums.priced
    (set594 ∪ set600)
    4898657759960 4898657760533 240 :=
  Sums.merge pay594 pay600 (by decide) (by decide)

private theorem pay606 : Sums.priced set606 4898657760533 4898657760790 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay612 : Sums.priced set612 4898657760790 4898657761042 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRLRLR : Sums.priced
    (set606 ∪ set612)
    4898657760533 4898657761042 240 :=
  Sums.merge pay606 pay612 (by decide) (by decide)

private theorem payRRLRL : Sums.priced
    ((set594 ∪ set600) ∪ (set606 ∪ set612))
    4898657759960 4898657761042 480 :=
  Sums.merge payRRLRLL payRRLRLR (by decide) (by decide)

private theorem pay618 : Sums.priced set618 4898657761042 4898657773909 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay624 : Sums.priced set624 4898657773909 4898657774290 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRLRRL : Sums.priced
    (set618 ∪ set624)
    4898657761042 4898657774290 240 :=
  Sums.merge pay618 pay624 (by decide) (by decide)

private theorem pay630 : Sums.priced set630 4898657774290 4898657774500 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay636 : Sums.priced set636 4898657774500 4898657774804 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRLRRR : Sums.priced
    (set630 ∪ set636)
    4898657774290 4898657774804 240 :=
  Sums.merge pay630 pay636 (by decide) (by decide)

private theorem payRRLRR : Sums.priced
    ((set618 ∪ set624) ∪ (set630 ∪ set636))
    4898657761042 4898657774804 480 :=
  Sums.merge payRRLRRL payRRLRRR (by decide) (by decide)

private theorem payRRLR : Sums.priced
    (((set594 ∪ set600) ∪ (set606 ∪ set612)) ∪ ((set618 ∪ set624) ∪ (set630 ∪ set636)))
    4898657759960 4898657774804 960 :=
  Sums.merge payRRLRL payRRLRR (by decide) (by decide)

private theorem payRRL : Sums.priced
    (((set552 ∪ (set558 ∪ set564)) ∪ ((set570 ∪ set576) ∪ (set582 ∪ set588))) ∪ (((set594
   ∪ set600) ∪ (set606 ∪ set612)) ∪ ((set618 ∪ set624) ∪ (set630 ∪ set636))))
    3108541792826 4898657774804 2245 :=
  Sums.merge payRRLL payRRLR (by decide) (by decide)

private theorem pay642 : Sums.priced set642 4898657774804 4898657774898 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay648 : Sums.priced set648 4898657774898 4898657775272 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRRLLL : Sums.priced
    (set642 ∪ set648)
    4898657774804 4898657775272 240 :=
  Sums.merge pay642 pay648 (by decide) (by decide)

private theorem pay654 : Sums.priced set654 4898657775272 4898658156635 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay660 : Sums.priced set660 4898658156635 4898658156953 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRRLLR : Sums.priced
    (set654 ∪ set660)
    4898657775272 4898658156953 240 :=
  Sums.merge pay654 pay660 (by decide) (by decide)

private theorem payRRRLL : Sums.priced
    ((set642 ∪ set648) ∪ (set654 ∪ set660))
    4898657774804 4898658156953 480 :=
  Sums.merge payRRRLLL payRRRLLR (by decide) (by decide)

private theorem pay666 : Sums.priced set666 4898658156953 4898658157197 110 := by
  unfold Sums.priced
  decide +kernel

private theorem pay672 : Sums.priced set672 4898658157197 4898658158102 110 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRRLRL : Sums.priced
    (set666 ∪ set672)
    4898658156953 4898658158102 220 :=
  Sums.merge pay666 pay672 (by decide) (by decide)

private theorem pay678 : Sums.priced set678 4898658158102 4898658402462 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay684 : Sums.priced set684 4898658402462 4898658402492 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRRLRR : Sums.priced
    (set678 ∪ set684)
    4898658158102 4898658402492 240 :=
  Sums.merge pay678 pay684 (by decide) (by decide)

private theorem payRRRLR : Sums.priced
    ((set666 ∪ set672) ∪ (set678 ∪ set684))
    4898658156953 4898658402492 460 :=
  Sums.merge payRRRLRL payRRRLRR (by decide) (by decide)

private theorem payRRRL : Sums.priced
    (((set642 ∪ set648) ∪ (set654 ∪ set660)) ∪ ((set666 ∪ set672) ∪ (set678 ∪ set684)))
    4898657774804 4898658402492 940 :=
  Sums.merge payRRRLL payRRRLR (by decide) (by decide)

private theorem pay690 : Sums.priced set690 4898658402492 4898658402524 120 := by
  unfold Sums.priced
  decide +kernel

private theorem pay696 : Sums.priced set696 4898658402524 4898658402635 110 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRRRLL : Sums.priced
    (set690 ∪ set696)
    4898658402492 4898658402635 230 :=
  Sums.merge pay690 pay696 (by decide) (by decide)

private theorem pay702 : Sums.priced set702 4898658402635 4898658402716 110 := by
  unfold Sums.priced
  decide +kernel

private theorem pay708 : Sums.priced set708 4898658402716 4898658402887 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRRRLR : Sums.priced
    (set702 ∪ set708)
    4898658402635 4898658402887 230 :=
  Sums.merge pay702 pay708 (by decide) (by decide)

private theorem payRRRRL : Sums.priced
    ((set690 ∪ set696) ∪ (set702 ∪ set708))
    4898658402492 4898658402887 460 :=
  Sums.merge payRRRRLL payRRRRLR (by decide) (by decide)

private theorem pay714 : Sums.priced set714 4898658402887 4898658402972 110 := by
  unfold Sums.priced
  decide +kernel

private theorem pay720 : Sums.priced set720 4898658402972 4898658403475 120 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRRRRL : Sums.priced
    (set714 ∪ set720)
    4898658402887 4898658403475 230 :=
  Sums.merge pay714 pay720 (by decide) (by decide)

private theorem pay726 : Sums.priced set726 4898658403475 4899434349715 170 := by
  unfold Sums.priced
  decide +kernel

private theorem pay732 : Sums.priced set732 4899434349715 4900314908168 100 := by
  unfold Sums.priced
  decide +kernel

private theorem payRRRRRR : Sums.priced
    (set726 ∪ set732)
    4898658403475 4900314908168 270 :=
  Sums.merge pay726 pay732 (by decide) (by decide)

private theorem payRRRRR : Sums.priced
    ((set714 ∪ set720) ∪ (set726 ∪ set732))
    4898658402887 4900314908168 500 :=
  Sums.merge payRRRRRL payRRRRRR (by decide) (by decide)

private theorem payRRRR : Sums.priced
    (((set690 ∪ set696) ∪ (set702 ∪ set708)) ∪ ((set714 ∪ set720) ∪ (set726 ∪ set732)))
    4898658402492 4900314908168 960 :=
  Sums.merge payRRRRL payRRRRR (by decide) (by decide)

private theorem payRRR : Sums.priced
    ((((set642 ∪ set648) ∪ (set654 ∪ set660)) ∪ ((set666 ∪ set672) ∪ (set678 ∪ set684))) ∪
   (((set690 ∪ set696) ∪ (set702 ∪ set708)) ∪ ((set714 ∪ set720) ∪ (set726 ∪ set732))))
    4898657774804 4900314908168 1900 :=
  Sums.merge payRRRL payRRRR (by decide) (by decide)

private theorem payRR : Sums.priced
    ((((set552 ∪ (set558 ∪ set564)) ∪ ((set570 ∪ set576) ∪ (set582 ∪ set588))) ∪ (((set594
   ∪ set600) ∪ (set606 ∪ set612)) ∪ ((set618 ∪ set624) ∪ (set630 ∪ set636)))) ∪
   ((((set642 ∪ set648) ∪ (set654 ∪ set660)) ∪ ((set666 ∪ set672) ∪ (set678 ∪ set684))) ∪
   (((set690 ∪ set696) ∪ (set702 ∪ set708)) ∪ ((set714 ∪ set720) ∪ (set726 ∪ set732)))))
    3108541792826 4900314908168 4145 :=
  Sums.merge payRRL payRRR (by decide) (by decide)

private theorem payR : Sums.priced
    (((((set366 ∪ (set372 ∪ set378)) ∪ ((set384 ∪ set390) ∪ (set396 ∪ set402))) ∪
   (((set408 ∪ set414) ∪ (set420 ∪ set426)) ∪ ((set432 ∪ set438) ∪ (set444 ∪ set450)))) ∪
   ((((set456 ∪ set462) ∪ (set468 ∪ set474)) ∪ ((set480 ∪ set486) ∪ (set492 ∪ set498))) ∪
   (((set504 ∪ set510) ∪ (set516 ∪ set522)) ∪ ((set528 ∪ set534) ∪ (set540 ∪ set546)))))
   ∪ ((((set552 ∪ (set558 ∪ set564)) ∪ ((set570 ∪ set576) ∪ (set582 ∪ set588))) ∪
   (((set594 ∪ set600) ∪ (set606 ∪ set612)) ∪ ((set618 ∪ set624) ∪ (set630 ∪ set636)))) ∪
   ((((set642 ∪ set648) ∪ (set654 ∪ set660)) ∪ ((set666 ∪ set672) ∪ (set678 ∪ set684))) ∪
   (((set690 ∪ set696) ∪ (set702 ∪ set708)) ∪ ((set714 ∪ set720) ∪ (set726 ∪ set732))))))
    3101952542215 4900314908168 9370 :=
  Sums.merge payRL payRR (by decide) (by decide)

private theorem payRoot : Sums.priced
    ((((((set0 ∪ (set6 ∪ set12)) ∪ ((set18 ∪ set24) ∪ (set30 ∪ set36))) ∪ (((set42 ∪
   set48) ∪ (set54 ∪ set60)) ∪ ((set66 ∪ set72) ∪ (set78 ∪ set84)))) ∪ (((set90 ∪ (set96
   ∪ set102)) ∪ ((set108 ∪ set114) ∪ (set120 ∪ set126))) ∪ (((set132 ∪ set138) ∪ (set144
   ∪ set150)) ∪ ((set156 ∪ set162) ∪ (set168 ∪ set174))))) ∪ ((((set180 ∪ (set186 ∪
   set192)) ∪ ((set198 ∪ set204) ∪ (set210 ∪ set216))) ∪ (((set222 ∪ set228) ∪ (set234 ∪
   set240)) ∪ ((set246 ∪ set252) ∪ (set258 ∪ set264)))) ∪ ((((set270 ∪ set276) ∪ (set282
   ∪ set288)) ∪ ((set294 ∪ set300) ∪ (set306 ∪ set312))) ∪ (((set318 ∪ set324) ∪ (set330
   ∪ set336)) ∪ ((set342 ∪ set348) ∪ (set354 ∪ set360)))))) ∪ (((((set366 ∪ (set372 ∪
   set378)) ∪ ((set384 ∪ set390) ∪ (set396 ∪ set402))) ∪ (((set408 ∪ set414) ∪ (set420 ∪
   set426)) ∪ ((set432 ∪ set438) ∪ (set444 ∪ set450)))) ∪ ((((set456 ∪ set462) ∪ (set468
   ∪ set474)) ∪ ((set480 ∪ set486) ∪ (set492 ∪ set498))) ∪ (((set504 ∪ set510) ∪ (set516
   ∪ set522)) ∪ ((set528 ∪ set534) ∪ (set540 ∪ set546))))) ∪ ((((set552 ∪ (set558 ∪
   set564)) ∪ ((set570 ∪ set576) ∪ (set582 ∪ set588))) ∪ (((set594 ∪ set600) ∪ (set606 ∪
   set612)) ∪ ((set618 ∪ set624) ∪ (set630 ∪ set636)))) ∪ ((((set642 ∪ set648) ∪ (set654
   ∪ set660)) ∪ ((set666 ∪ set672) ∪ (set678 ∪ set684))) ∪ (((set690 ∪ set696) ∪ (set702
   ∪ set708)) ∪ ((set714 ∪ set720) ∪ (set726 ∪ set732)))))))
    404523938753 4900314908168 24570 :=
  Sums.merge payL payR (by decide) (by decide)

/-- Sum of the checked orbit prices for this ledger. -/
theorem total_price : actualPrice 5 slate = 5945940 := by
  exact Sums.finish (s := 5) (k := 5945940) payRoot (by decide)

end Cyc22.Rect.Grading.Regular.Tide.Coast.Zone45
