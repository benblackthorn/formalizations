module

public import Cyc22TideMasks

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast

open Shared93 Keel.Pair

/-- Second masks retained by checkHigh for sizes 3 and 4 with first mask 46. -/
@[expose] def high34n46 : List ℕ :=
  [110,115,205,248,285,302,334,358,362,364,406,419,628,647,666,738,779,805,818,936,1051,1180,
   1202,1222,1287,1336,1418,1444,1577,1610,1804]

private theorem filter_high34n46_width5part0 :
    width5part0.filter (checkHigh 3 4 46 []) =
      [110,115,205,248,285,302,334,358,362,364,406,419] := by
  decide +kernel

private theorem filter_high34n46_width5part1 :
    width5part1.filter (checkHigh 3 4 46 []) =
      [628,647,666,738,779,805,818] := by
  decide +kernel

private theorem filter_high34n46_width5part2 :
    width5part2.filter (checkHigh 3 4 46 []) =
      [936,1051,1180,1202,1222,1287,1336] := by
  decide +kernel

private theorem filter_high34n46_width5part3 :
    width5part3.filter (checkHigh 3 4 46 []) =
      [1418,1444,1577,1610,1804] := by
  decide +kernel

private theorem filter_high34n46 :
    width5.filter (checkHigh 3 4 46 []) = high34n46 := by
  simp only [width5, List.filter_append,
    filter_high34n46_width5part0,
    filter_high34n46_width5part1,
    filter_high34n46_width5part2,
    filter_high34n46_width5part3]
  decide +kernel

theorem mem_high34n46 {D : Finset Key}
    (hd : D ∈ bunch (4+1)) (ha : acceptedHigh 3 4 (decode 46,D) = true)
    (hl : Lead (decode 46,D)) : digitCode D ∈ high34n46 :=
  high_from_filter (ds := [])
    mem_width5 (by decide +kernel) filter_high34n46 hd ha hl

/-- Second masks retained by checkHigh for sizes 3 and 4 with first mask 53. -/
@[expose] def high34n53 : List ℕ :=
  [61,94,151,205,242,299,339,376,412,422,481,563,597,684,775,793,1051,1109,1187,1380,1425,1557,
   1574,1605,1617,1620,1712,1825]

private theorem filter_high34n53_width5part0 :
    width5part0.filter (checkHigh 3 4 53 []) =
      [61,94,151,205,242,299,339,376,412,422] := by
  decide +kernel

private theorem filter_high34n53_width5part1 :
    width5part1.filter (checkHigh 3 4 53 []) =
      [481,563,597,684,775,793] := by
  decide +kernel

private theorem filter_high34n53_width5part2 :
    width5part2.filter (checkHigh 3 4 53 []) =
      [1051,1109,1187] := by
  decide +kernel

private theorem filter_high34n53_width5part3 :
    width5part3.filter (checkHigh 3 4 53 []) =
      [1380,1425,1557,1574,1605,1617,1620,1712,1825] := by
  decide +kernel

private theorem filter_high34n53 :
    width5.filter (checkHigh 3 4 53 []) = high34n53 := by
  simp only [width5, List.filter_append,
    filter_high34n53_width5part0,
    filter_high34n53_width5part1,
    filter_high34n53_width5part2,
    filter_high34n53_width5part3]
  decide +kernel

theorem mem_high34n53 {D : Finset Key}
    (hd : D ∈ bunch (4+1)) (ha : acceptedHigh 3 4 (decode 53,D) = true)
    (hl : Lead (decode 53,D)) : digitCode D ∈ high34n53 :=
  high_from_filter (ds := [])
    mem_width5 (by decide +kernel) filter_high34n53 hd ha hl

/-- Second masks retained by checkHigh for sizes 3 and 4 with first mask 240. -/
@[expose] def high34n240 : List ℕ :=
  [55,122,203,241,348,361,409,419,484,570,602,613,618,626,661,678,962,1123,1171,1194]

private theorem filter_high34n240_width5part0 :
    width5part0.filter (checkHigh 3 4 240 [⟨10,by decide⟩]) =
      [55,122,203,241,348,361,409,419] := by
  decide +kernel

private theorem filter_high34n240_width5part1 :
    width5part1.filter (checkHigh 3 4 240 [⟨10,by decide⟩]) =
      [484,570,602,613,618,626,661,678] := by
  decide +kernel

private theorem filter_high34n240_width5part2 :
    width5part2.filter (checkHigh 3 4 240 [⟨10,by decide⟩]) =
      [962,1123,1171,1194] := by
  decide +kernel

private theorem filter_high34n240_width5part3 :
    width5part3.filter (checkHigh 3 4 240 [⟨10,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high34n240 :
    width5.filter (checkHigh 3 4 240 [⟨10,by decide⟩]) = high34n240 := by
  simp only [width5, List.filter_append,
    filter_high34n240_width5part0,
    filter_high34n240_width5part1,
    filter_high34n240_width5part2,
    filter_high34n240_width5part3]
  decide +kernel

theorem mem_high34n240 {D : Finset Key}
    (hd : D ∈ bunch (4+1)) (ha : acceptedHigh 3 4 (decode 240,D) = true)
    (hl : Lead (decode 240,D)) : digitCode D ∈ high34n240 :=
  high_from_filter (ds := [⟨10,by decide⟩])
    mem_width5 (by decide +kernel) filter_high34n240 hd ha hl

/-- Second masks retained by checkHigh for sizes 3 and 4 with first mask 360. -/
@[expose] def high34n360 : List ℕ :=
  [61,230,241,302,307,342,361,409,458,570,590,613,781,866,1114,1123,1291]

private theorem filter_high34n360_width5part0 :
    width5part0.filter (checkHigh 3 4 360 [⟨10,by decide⟩]) =
      [61,230,241,302,307,342,361,409,458] := by
  decide +kernel

private theorem filter_high34n360_width5part1 :
    width5part1.filter (checkHigh 3 4 360 [⟨10,by decide⟩]) =
      [570,590,613,781,866] := by
  decide +kernel

private theorem filter_high34n360_width5part2 :
    width5part2.filter (checkHigh 3 4 360 [⟨10,by decide⟩]) =
      [1114,1123,1291] := by
  decide +kernel

private theorem filter_high34n360_width5part3 :
    width5part3.filter (checkHigh 3 4 360 [⟨10,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high34n360 :
    width5.filter (checkHigh 3 4 360 [⟨10,by decide⟩]) = high34n360 := by
  simp only [width5, List.filter_append,
    filter_high34n360_width5part0,
    filter_high34n360_width5part1,
    filter_high34n360_width5part2,
    filter_high34n360_width5part3]
  decide +kernel

theorem mem_high34n360 {D : Finset Key}
    (hd : D ∈ bunch (4+1)) (ha : acceptedHigh 3 4 (decode 360,D) = true)
    (hl : Lead (decode 360,D)) : digitCode D ∈ high34n360 :=
  high_from_filter (ds := [⟨10,by decide⟩])
    mem_width5 (by decide +kernel) filter_high34n360 hd ha hl

end Cyc22.Rect.Grading.Regular.Tide.Coast
