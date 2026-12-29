module

public import Cyc22TideMasks

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast

open Shared93 Keel.Pair

/-- Second masks retained by checkHigh for sizes 4 and 5 with first mask 47. -/
@[expose] def high45n47 : List ℕ :=
  [190,221,235,317,347,359,407,504,571,599,655,756,876,882,924,938,945,966,969,1079,1103,1260,
   1266,1372,1386,1393,1434,1446,1449,1477,1596,1626,1638,1641,1686,1689,1701,1731,1806,1813,
   1827]

private theorem filter_high45n47_width6part0 :
    width6part0.filter (checkHigh 4 5 47 []) =
      [190,221,235,317,347,359,407,504,571,599,655] := by
  decide +kernel

private theorem filter_high45n47_width6part1 :
    width6part1.filter (checkHigh 4 5 47 []) =
      [756,876,882,924,938,945,966,969,1079,1103] := by
  decide +kernel

private theorem filter_high45n47_width6part2 :
    width6part2.filter (checkHigh 4 5 47 []) =
      [1260,1266,1372,1386,1393,1434,1446,1449,1477] := by
  decide +kernel

private theorem filter_high45n47_width6part3 :
    width6part3.filter (checkHigh 4 5 47 []) =
      [1596,1626,1638,1641,1686,1689,1701,1731,1806,1813,1827] := by
  decide +kernel

private theorem filter_high45n47 :
    width6.filter (checkHigh 4 5 47 []) = high45n47 := by
  simp only [width6, List.filter_append,
    filter_high45n47_width6part0,
    filter_high45n47_width6part1,
    filter_high45n47_width6part2,
    filter_high45n47_width6part3]
  decide +kernel

theorem mem_high45n47 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 4 5 (decode 47,D) = true)
    (hl : Lead (decode 47,D)) : digitCode D ∈ high45n47 :=
  high_from_filter (ds := [])
    mem_width6 (by decide +kernel) filter_high45n47 hd ha hl

/-- Second masks retained by checkHigh for sizes 4 and 5 with first mask 220. -/
@[expose] def high45n220 : List ℕ :=
  [190,221,235,317,347,359,407,504,571,599,655,756,876,882,924,938,945,966,969,1079,1103,1260,
   1266,1372,1386,1393,1434,1446,1449,1477,1596,1626,1638,1641,1686,1689,1701,1731,1806,1813,
   2000]

private theorem filter_high45n220_width6part0 :
    width6part0.filter (checkHigh 4 5 220 []) =
      [190,221,235,317,347,359,407,504,571,599,655] := by
  decide +kernel

private theorem filter_high45n220_width6part1 :
    width6part1.filter (checkHigh 4 5 220 []) =
      [756,876,882,924,938,945,966,969,1079,1103] := by
  decide +kernel

private theorem filter_high45n220_width6part2 :
    width6part2.filter (checkHigh 4 5 220 []) =
      [1260,1266,1372,1386,1393,1434,1446,1449,1477] := by
  decide +kernel

private theorem filter_high45n220_width6part3 :
    width6part3.filter (checkHigh 4 5 220 []) =
      [1596,1626,1638,1641,1686,1689,1701,1731,1806,1813,2000] := by
  decide +kernel

private theorem filter_high45n220 :
    width6.filter (checkHigh 4 5 220 []) = high45n220 := by
  simp only [width6, List.filter_append,
    filter_high45n220_width6part0,
    filter_high45n220_width6part1,
    filter_high45n220_width6part2,
    filter_high45n220_width6part3]
  decide +kernel

theorem mem_high45n220 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 4 5 (decode 220,D) = true)
    (hl : Lead (decode 220,D)) : digitCode D ∈ high45n220 :=
  high_from_filter (ds := [])
    mem_width6 (by decide +kernel) filter_high45n220 hd ha hl

/-- Second masks retained by checkHigh for sizes 4 and 5 with first mask 234. -/
@[expose] def high45n234 : List ℕ :=
  [190,221,235,317,347,359,407,504,571,599,655,756,876,882,924,938,945,966,969,1079,1103,1260,
   1266,1372,1386,1393,1434,1446,1449,1477,1596,1626,1638,1641,1686,1689,1701,1731,1806,1827,
   2000]

private theorem filter_high45n234_width6part0 :
    width6part0.filter (checkHigh 4 5 234 []) =
      [190,221,235,317,347,359,407,504,571,599,655] := by
  decide +kernel

private theorem filter_high45n234_width6part1 :
    width6part1.filter (checkHigh 4 5 234 []) =
      [756,876,882,924,938,945,966,969,1079,1103] := by
  decide +kernel

private theorem filter_high45n234_width6part2 :
    width6part2.filter (checkHigh 4 5 234 []) =
      [1260,1266,1372,1386,1393,1434,1446,1449,1477] := by
  decide +kernel

private theorem filter_high45n234_width6part3 :
    width6part3.filter (checkHigh 4 5 234 []) =
      [1596,1626,1638,1641,1686,1689,1701,1731,1806,1827,2000] := by
  decide +kernel

private theorem filter_high45n234 :
    width6.filter (checkHigh 4 5 234 []) = high45n234 := by
  simp only [width6, List.filter_append,
    filter_high45n234_width6part0,
    filter_high45n234_width6part1,
    filter_high45n234_width6part2,
    filter_high45n234_width6part3]
  decide +kernel

theorem mem_high45n234 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 4 5 (decode 234,D) = true)
    (hl : Lead (decode 234,D)) : digitCode D ∈ high45n234 :=
  high_from_filter (ds := [])
    mem_width6 (by decide +kernel) filter_high45n234 hd ha hl

/-- Second masks retained by checkHigh for sizes 4 and 5 with first mask 241. -/
@[expose] def high45n241 : List ℕ :=
  [190,221,235,317,347,359,407,504,571,599,655,756,876,882,924,938,966,1079,1103,1266,1386,
   1434,1446,1638,1686]

private theorem filter_high45n241_width6part0 :
    width6part0.filter (checkHigh 4 5 241 [⟨10,by decide⟩]) =
      [190,221,235,317,347,359,407,504,571,599,655] := by
  decide +kernel

private theorem filter_high45n241_width6part1 :
    width6part1.filter (checkHigh 4 5 241 [⟨10,by decide⟩]) =
      [756,876,882,924,938,966,1079,1103] := by
  decide +kernel

private theorem filter_high45n241_width6part2 :
    width6part2.filter (checkHigh 4 5 241 [⟨10,by decide⟩]) =
      [1266,1386,1434,1446] := by
  decide +kernel

private theorem filter_high45n241_width6part3 :
    width6part3.filter (checkHigh 4 5 241 [⟨10,by decide⟩]) =
      [1638,1686] := by
  decide +kernel

private theorem filter_high45n241 :
    width6.filter (checkHigh 4 5 241 [⟨10,by decide⟩]) = high45n241 := by
  simp only [width6, List.filter_append,
    filter_high45n241_width6part0,
    filter_high45n241_width6part1,
    filter_high45n241_width6part2,
    filter_high45n241_width6part3]
  decide +kernel

theorem mem_high45n241 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 4 5 (decode 241,D) = true)
    (hl : Lead (decode 241,D)) : digitCode D ∈ high45n241 :=
  high_from_filter (ds := [⟨10,by decide⟩])
    mem_width6 (by decide +kernel) filter_high45n241 hd ha hl

/-- Second masks retained by checkHigh for sizes 4 and 5 with first mask 361. -/
@[expose] def high45n361 : List ℕ :=
  [190,221,235,317,347,359,407,504,571,599,655,756,876,882,924,938,966,1079,1103,1266,1386,
   1434,1446,1638,1806]

private theorem filter_high45n361_width6part0 :
    width6part0.filter (checkHigh 4 5 361 [⟨10,by decide⟩]) =
      [190,221,235,317,347,359,407,504,571,599,655] := by
  decide +kernel

private theorem filter_high45n361_width6part1 :
    width6part1.filter (checkHigh 4 5 361 [⟨10,by decide⟩]) =
      [756,876,882,924,938,966,1079,1103] := by
  decide +kernel

private theorem filter_high45n361_width6part2 :
    width6part2.filter (checkHigh 4 5 361 [⟨10,by decide⟩]) =
      [1266,1386,1434,1446] := by
  decide +kernel

private theorem filter_high45n361_width6part3 :
    width6part3.filter (checkHigh 4 5 361 [⟨10,by decide⟩]) =
      [1638,1806] := by
  decide +kernel

private theorem filter_high45n361 :
    width6.filter (checkHigh 4 5 361 [⟨10,by decide⟩]) = high45n361 := by
  simp only [width6, List.filter_append,
    filter_high45n361_width6part0,
    filter_high45n361_width6part1,
    filter_high45n361_width6part2,
    filter_high45n361_width6part3]
  decide +kernel

theorem mem_high45n361 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 4 5 (decode 361,D) = true)
    (hl : Lead (decode 361,D)) : digitCode D ∈ high45n361 :=
  high_from_filter (ds := [⟨10,by decide⟩])
    mem_width6 (by decide +kernel) filter_high45n361 hd ha hl

/-- Second masks retained by checkHigh for sizes 4 and 5 with first mask 570. -/
@[expose] def high45n570 : List ℕ :=
  [190,221,235,347,407,504,571,756,966]

private theorem filter_high45n570_width6part0 :
    width6part0.filter (checkHigh 4 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) =
      [190,221,235,347,407,504,571] := by
  decide +kernel

private theorem filter_high45n570_width6part1 :
    width6part1.filter (checkHigh 4 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) =
      [756,966] := by
  decide +kernel

private theorem filter_high45n570_width6part2 :
    width6part2.filter (checkHigh 4 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high45n570_width6part3 :
    width6part3.filter (checkHigh 4 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high45n570 :
    width6.filter (checkHigh 4 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) = high45n570 := by
  simp only [width6, List.filter_append,
    filter_high45n570_width6part0,
    filter_high45n570_width6part1,
    filter_high45n570_width6part2,
    filter_high45n570_width6part3]
  decide +kernel

theorem mem_high45n570 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 4 5 (decode 570,D) = true)
    (hl : Lead (decode 570,D)) : digitCode D ∈ high45n570 :=
  high_from_filter (ds := [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩])
    mem_width6 (by decide +kernel) filter_high45n570 hd ha hl

end Cyc22.Rect.Grading.Regular.Tide.Coast
