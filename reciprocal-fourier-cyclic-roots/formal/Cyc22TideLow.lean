module

public import Cyc22TideMasks

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast

open Shared93 Keel.Pair

/-- Second masks retained by the dilation comparisons for size 2 and first mask 96. -/
@[expose] def low2y96 : List ℕ :=
  [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,
   98,100,104,112,131,133,134,137,138,140,145,146,148,152,162,164,168,176,194,196,200,259,261,
   262,265,266,268,274,276,280,290,292,296,322,324,386,388,515,517,518,522,524,530,532,546,548,
   578,642,770,1027,1030,1034,1042,1058]

private theorem filter_low2y96_width3part0 :
    width3part0.filter (ties [⟨10,by decide⟩]) =
      [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,
       84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,162,164,168,176,194,
       196,200,259,261,262,265,266,268,274,276,280,290,292,296,322,324,386,388,515,517,518,
       522,524,530,532,546,548,578,642,770] := by
  decide +kernel

private theorem filter_low2y96_width3part1 :
    width3part1.filter (ties [⟨10,by decide⟩]) =
      [1027,1030,1034,1042,1058] := by
  decide +kernel

private theorem filter_low2y96 :
    width3.filter (ties [⟨10,by decide⟩]) = low2y96 := by
  simp only [width3, List.filter_append,
    filter_low2y96_width3part0,
    filter_low2y96_width3part1]
  decide +kernel

theorem mem_low2y96 {Z : Finset Key}
    (hz : Z ∈ bunch (2+1)) (hl : Lead (decode 96,Z)) : digitCode Z ∈ low2y96 :=
  low_from_filter (ds := [⟨10,by decide⟩]) mem_width3 (by decide +kernel) filter_low2y96 hz hl

/-- Second masks retained by the dilation comparisons for size 3 and first mask 52. -/
@[expose] def low3y52 : List ℕ := width4

private theorem filter_low3y52 : width4.filter (ties []) = low3y52 := by
  decide +kernel

theorem mem_low3y52 {Z : Finset Key}
    (hz : Z ∈ bunch (3+1)) (hl : Lead (decode 52,Z)) : digitCode Z ∈ low3y52 :=
  low_from_filter (ds := []) mem_width4 (by decide +kernel) filter_low3y52 hz hl

/-- Second masks retained by the dilation comparisons for size 3 and first mask 97. -/
@[expose] def low3y97 : List ℕ :=
  [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,
   106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,
   178,180,184,195,197,198,201,202,204,210,212,216,226,228,232,240,263,267,269,270,275,277,278,
   281,282,284,291,293,294,297,298,300,306,308,312,323,325,326,330,332,338,340,344,354,356,360,
   387,389,390,394,396,402,404,408,418,420,450,452,519,523,525,526,531,533,534,538,540,547,549,
   550,554,556,562,564,579,582,586,588,594,596,610,612,643,646,650,652,658,660,674,706,771,774,
   778,780,786,802,834,898,1031,1035,1038,1043,1046,1050,1059,1062,1066,1074,1094,1098,1106,
   1122,1158,1162,1170,1286,1290,1542]

private theorem filter_low3y97_width4part0 :
    width4part0.filter (ties [⟨10,by decide⟩]) =
      [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,
       102,105,106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,
       169,170,172,177,178,180,184,195,197,198,201,202,204,210,212,216,226,228,232,240,263,
       267,269,270,275,277,278,281,282,284,291,293,294,297,298,300,306,308,312,323,325,326,
       330,332,338,340,344,354,356,360,387,389,390,394,396,402,404,408] := by
  decide +kernel

private theorem filter_low3y97_width4part1 :
    width4part1.filter (ties [⟨10,by decide⟩]) =
      [418,420,450,452,519,523,525,526,531,533,534,538,540,547,549,550,554,556,562,564,579,
       582,586,588,594,596,610,612,643,646,650,652,658,660,674,706,771,774,778,780,786,802,
       834,898,1031,1035,1038,1043,1046,1050,1059,1062,1066,1074] := by
  decide +kernel

private theorem filter_low3y97_width4part2 :
    width4part2.filter (ties [⟨10,by decide⟩]) =
      [1094,1098,1106,1122,1158,1162,1170,1286,1290,1542] := by
  decide +kernel

private theorem filter_low3y97 :
    width4.filter (ties [⟨10,by decide⟩]) = low3y97 := by
  simp only [width4, List.filter_append,
    filter_low3y97_width4part0,
    filter_low3y97_width4part1,
    filter_low3y97_width4part2]
  decide +kernel

theorem mem_low3y97 {Z : Finset Key}
    (hz : Z ∈ bunch (3+1)) (hl : Lead (decode 97,Z)) : digitCode Z ∈ low3y97 :=
  low_from_filter (ds := [⟨10,by decide⟩]) mem_width4 (by decide +kernel) filter_low3y97 hz hl

/-- Second masks retained by the dilation comparisons for size 4 and first mask 46. -/
@[expose] def low4y46 : List ℕ := width5

private theorem filter_low4y46 : width5.filter (ties []) = low4y46 := by
  decide +kernel

theorem mem_low4y46 {Z : Finset Key}
    (hz : Z ∈ bunch (4+1)) (hl : Lead (decode 46,Z)) : digitCode Z ∈ low4y46 :=
  low_from_filter (ds := []) mem_width5 (by decide +kernel) filter_low4y46 hz hl

/-- Second masks retained by the dilation comparisons for size 4 and first mask 53. -/
@[expose] def low4y53 : List ℕ := low4y46

theorem mem_low4y53 {Z : Finset Key}
    (hz : Z ∈ bunch (4+1)) (hl : Lead (decode 53,Z)) : digitCode Z ∈ low4y53 :=
  low_from_filter (ds := []) mem_width5 (by decide +kernel) filter_low4y46 hz hl

/-- Second masks retained by the dilation comparisons for size 4 and first mask 240. -/
@[expose] def low4y240 : List ℕ :=
  [31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,
   158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,218,220,227,229,
   230,233,234,236,241,242,244,248,271,279,283,285,286,295,299,301,302,307,309,310,313,314,316,
   327,331,333,334,339,341,342,345,346,348,355,357,358,361,362,364,370,372,376,391,395,397,398,
   403,405,406,409,410,412,419,421,422,426,428,434,436,440,451,453,454,458,460,466,468,482,484,
   527,535,539,541,542,551,555,557,558,563,565,566,570,572,583,587,589,590,595,597,598,602,604,
   611,613,614,618,620,626,628,647,651,653,654,659,661,662,666,668,675,678,682,684,690,692,707,
   710,714,716,722,738,775,779,781,782,787,790,794,796,803,806,810,812,818,835,838,842,850,866,
   899,902,906,914,930,962,1039,1047,1051,1054,1063,1067,1070,1075,1078,1082,1095,1099,1102,
   1107,1110,1114,1123,1126,1130,1138,1159,1163,1166,1171,1174,1178,1190,1194,1202,1222,1226,
   1287,1291,1294,1302,1306,1318,1322,1350,1414,1543,1550,1558,1574]

private theorem filter_low4y240_width5part0 :
    width5part0.filter (ties [⟨10,by decide⟩]) =
      [31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,
       155,157,158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,
       218,220,227,229,230,233,234,236,241,242,244,248,271,279,283,285,286,295,299,301,302,
       307,309,310,313,314,316,327,331,333,334,339,341,342,345,346,348,355,357,358,361,362,
       364,370,372,376,391,395,397,398,403,405,406,409,410,412,419,421,422,426,428,434,436,
       440,451,453,454,458] := by
  decide +kernel

private theorem filter_low4y240_width5part1 :
    width5part1.filter (ties [⟨10,by decide⟩]) =
      [460,466,468,482,484,527,535,539,541,542,551,555,557,558,563,565,566,570,572,583,587,
       589,590,595,597,598,602,604,611,613,614,618,620,626,628,647,651,653,654,659,661,662,
       666,668,675,678,682,684,690,692,707,710,714,716,722,738,775,779,781,782,787,790,794,
       796,803,806,810,812,818,835,838,842,850,866,899] := by
  decide +kernel

private theorem filter_low4y240_width5part2 :
    width5part2.filter (ties [⟨10,by decide⟩]) =
      [902,906,914,930,962,1039,1047,1051,1054,1063,1067,1070,1075,1078,1082,1095,1099,
       1102,1107,1110,1114,1123,1126,1130,1138,1159,1163,1166,1171,1174,1178,1190,1194,
       1202,1222,1226,1287,1291,1294,1302,1306,1318,1322,1350] := by
  decide +kernel

private theorem filter_low4y240_width5part3 :
    width5part3.filter (ties [⟨10,by decide⟩]) =
      [1414,1543,1550,1558,1574] := by
  decide +kernel

private theorem filter_low4y240 :
    width5.filter (ties [⟨10,by decide⟩]) = low4y240 := by
  simp only [width5, List.filter_append,
    filter_low4y240_width5part0,
    filter_low4y240_width5part1,
    filter_low4y240_width5part2,
    filter_low4y240_width5part3]
  decide +kernel

theorem mem_low4y240 {Z : Finset Key}
    (hz : Z ∈ bunch (4+1)) (hl : Lead (decode 240,Z)) : digitCode Z ∈ low4y240 :=
  low_from_filter (ds := [⟨10,by decide⟩]) mem_width5 (by decide +kernel) filter_low4y240 hz hl

/-- Second masks retained by the dilation comparisons for size 4 and first mask 360. -/
@[expose] def low4y360 : List ℕ := low4y240

theorem mem_low4y360 {Z : Finset Key}
    (hz : Z ∈ bunch (4+1)) (hl : Lead (decode 360,Z)) : digitCode Z ∈ low4y360 :=
  low_from_filter (ds := [⟨10,by decide⟩]) mem_width5 (by decide +kernel) filter_low4y240 hz hl

end Cyc22.Rect.Grading.Regular.Tide.Coast
