module

public import Cyc22TideMasks

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast

open Shared93 Keel.Pair

/-- Second masks retained by checkHigh for sizes 3 and 5 with first mask 47. -/
@[expose] def high35n47 : List ℕ :=
  [125,190,347,366,567,606,873,1085,1117,1133,1141,1145,1148,1258,1295,1303,1319,1351,1415,
   1449,1638,1699,1799]

private theorem filter_high35n47_width6part0 :
    width6part0.filter (checkHigh 3 5 47 []) =
      [125,190,347,366,567,606] := by
  decide +kernel

private theorem filter_high35n47_width6part1 :
    width6part1.filter (checkHigh 3 5 47 []) =
      [873,1085,1117,1133,1141,1145,1148] := by
  decide +kernel

private theorem filter_high35n47_width6part2 :
    width6part2.filter (checkHigh 3 5 47 []) =
      [1258,1295,1303,1319,1351,1415,1449] := by
  decide +kernel

private theorem filter_high35n47_width6part3 :
    width6part3.filter (checkHigh 3 5 47 []) =
      [1638,1699,1799] := by
  decide +kernel

private theorem filter_high35n47 :
    width6.filter (checkHigh 3 5 47 []) = high35n47 := by
  simp only [width6, List.filter_append,
    filter_high35n47_width6part0,
    filter_high35n47_width6part1,
    filter_high35n47_width6part2,
    filter_high35n47_width6part3]
  decide +kernel

theorem mem_high35n47 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 3 5 (decode 47,D) = true)
    (hl : Lead (decode 47,D)) : digitCode D ∈ high35n47 :=
  high_from_filter (ds := [])
    mem_width6 (by decide +kernel) filter_high35n47 hd ha hl

/-- Second masks retained by checkHigh for sizes 3 and 5 with first mask 220. -/
@[expose] def high35n220 : List ℕ :=
  [123,189,343,438,473,605,606,636,732,860,1086,1103,1241,1266,1369,1433,1481,1489,1496,1628]

private theorem filter_high35n220_width6part0 :
    width6part0.filter (checkHigh 3 5 220 []) =
      [123,189,343,438,473,605,606,636] := by
  decide +kernel

private theorem filter_high35n220_width6part1 :
    width6part1.filter (checkHigh 3 5 220 []) =
      [732,860,1086,1103] := by
  decide +kernel

private theorem filter_high35n220_width6part2 :
    width6part2.filter (checkHigh 3 5 220 []) =
      [1241,1266,1369,1433,1481,1489,1496] := by
  decide +kernel

private theorem filter_high35n220_width6part3 :
    width6part3.filter (checkHigh 3 5 220 []) =
      [1628] := by
  decide +kernel

private theorem filter_high35n220 :
    width6.filter (checkHigh 3 5 220 []) = high35n220 := by
  simp only [width6, List.filter_append,
    filter_high35n220_width6part0,
    filter_high35n220_width6part1,
    filter_high35n220_width6part2,
    filter_high35n220_width6part3]
  decide +kernel

theorem mem_high35n220 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 3 5 (decode 220,D) = true)
    (hl : Lead (decode 220,D)) : digitCode D ∈ high35n220 :=
  high_from_filter (ds := [])
    mem_width6 (by decide +kernel) filter_high35n220 hd ha hl

/-- Second masks retained by checkHigh for sizes 3 and 5 with first mask 234. -/
@[expose] def high35n234 : List ℕ :=
  [95,237,462,483,504,655,940,1071,1083,1131,1195,1223,1323,1394,1446,1579,1626,1644,1762,1930]

private theorem filter_high35n234_width6part0 :
    width6part0.filter (checkHigh 3 5 234 []) =
      [95,237,462,483,504,655] := by
  decide +kernel

private theorem filter_high35n234_width6part1 :
    width6part1.filter (checkHigh 3 5 234 []) =
      [940,1071,1083,1131] := by
  decide +kernel

private theorem filter_high35n234_width6part2 :
    width6part2.filter (checkHigh 3 5 234 []) =
      [1195,1223,1323,1394,1446,1579] := by
  decide +kernel

private theorem filter_high35n234_width6part3 :
    width6part3.filter (checkHigh 3 5 234 []) =
      [1626,1644,1762,1930] := by
  decide +kernel

private theorem filter_high35n234 :
    width6.filter (checkHigh 3 5 234 []) = high35n234 := by
  simp only [width6, List.filter_append,
    filter_high35n234_width6part0,
    filter_high35n234_width6part1,
    filter_high35n234_width6part2,
    filter_high35n234_width6part3]
  decide +kernel

theorem mem_high35n234 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 3 5 (decode 234,D) = true)
    (hl : Lead (decode 234,D)) : digitCode D ∈ high35n234 :=
  high_from_filter (ds := [])
    mem_width6 (by decide +kernel) filter_high35n234 hd ha hl

/-- Second masks retained by checkHigh for sizes 3 and 5 with first mask 241. -/
@[expose] def high35n241 : List ℕ :=
  [237,411,413,441,573,599,634,739,1223]

private theorem filter_high35n241_width6part0 :
    width6part0.filter (checkHigh 3 5 241 [⟨10,by decide⟩]) =
      [237,411,413,441,573,599,634] := by
  decide +kernel

private theorem filter_high35n241_width6part1 :
    width6part1.filter (checkHigh 3 5 241 [⟨10,by decide⟩]) =
      [739] := by
  decide +kernel

private theorem filter_high35n241_width6part2 :
    width6part2.filter (checkHigh 3 5 241 [⟨10,by decide⟩]) =
      [1223] := by
  decide +kernel

private theorem filter_high35n241_width6part3 :
    width6part3.filter (checkHigh 3 5 241 [⟨10,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high35n241 :
    width6.filter (checkHigh 3 5 241 [⟨10,by decide⟩]) = high35n241 := by
  simp only [width6, List.filter_append,
    filter_high35n241_width6part0,
    filter_high35n241_width6part1,
    filter_high35n241_width6part2,
    filter_high35n241_width6part3]
  decide +kernel

theorem mem_high35n241 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 3 5 (decode 241,D) = true)
    (hl : Lead (decode 241,D)) : digitCode D ∈ high35n241 :=
  high_from_filter (ds := [⟨10,by decide⟩])
    mem_width6 (by decide +kernel) filter_high35n241 hd ha hl

/-- Second masks retained by checkHigh for sizes 3 and 5 with first mask 361. -/
@[expose] def high35n361 : List ℕ :=
  [123,237,359,559,605,858,938,1295,1307,1323]

private theorem filter_high35n361_width6part0 :
    width6part0.filter (checkHigh 3 5 361 [⟨10,by decide⟩]) =
      [123,237,359,559,605] := by
  decide +kernel

private theorem filter_high35n361_width6part1 :
    width6part1.filter (checkHigh 3 5 361 [⟨10,by decide⟩]) =
      [858,938] := by
  decide +kernel

private theorem filter_high35n361_width6part2 :
    width6part2.filter (checkHigh 3 5 361 [⟨10,by decide⟩]) =
      [1295,1307,1323] := by
  decide +kernel

private theorem filter_high35n361_width6part3 :
    width6part3.filter (checkHigh 3 5 361 [⟨10,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high35n361 :
    width6.filter (checkHigh 3 5 361 [⟨10,by decide⟩]) = high35n361 := by
  simp only [width6, List.filter_append,
    filter_high35n361_width6part0,
    filter_high35n361_width6part1,
    filter_high35n361_width6part2,
    filter_high35n361_width6part3]
  decide +kernel

theorem mem_high35n361 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 3 5 (decode 361,D) = true)
    (hl : Lead (decode 361,D)) : digitCode D ∈ high35n361 :=
  high_from_filter (ds := [⟨10,by decide⟩])
    mem_width6 (by decide +kernel) filter_high35n361 hd ha hl

/-- Second masks retained by checkHigh for sizes 3 and 5 with first mask 570. -/
@[expose] def high35n570 : List ℕ := high25n570

private theorem filter_high35n570_width6part0 :
    width6part0.filter (checkHigh 3 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) =
      [63,123,187,315,559,571,574] := by
  decide +kernel

private theorem filter_high35n570_width6part1 :
    width6part1.filter (checkHigh 3 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high35n570_width6part2 :
    width6part2.filter (checkHigh 3 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high35n570_width6part3 :
    width6part3.filter (checkHigh 3 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high35n570 :
    width6.filter (checkHigh 3 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) = high35n570 := by
  simp only [width6, List.filter_append,
    filter_high35n570_width6part0,
    filter_high35n570_width6part1,
    filter_high35n570_width6part2,
    filter_high35n570_width6part3]
  decide +kernel

theorem mem_high35n570 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 3 5 (decode 570,D) = true)
    (hl : Lead (decode 570,D)) : digitCode D ∈ high35n570 :=
  high_from_filter (ds := [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩])
    mem_width6 (by decide +kernel) filter_high35n570 hd ha hl

end Cyc22.Rect.Grading.Regular.Tide.Coast
