module

public import Cyc22TideMasks

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast

open Shared93 Keel.Pair

/-- Second masks retained by checkHigh for sizes 2 and 5 with first mask 47. -/
@[expose] def high25n47 : List ℕ :=
  [317,366,543,559,591,655,783,1086,1197,1323,1551]

private theorem filter_high25n47_width6part0 :
    width6part0.filter (checkHigh 2 5 47 []) =
      [317,366,543,559,591,655] := by
  decide +kernel

private theorem filter_high25n47_width6part1 :
    width6part1.filter (checkHigh 2 5 47 []) =
      [783,1086] := by
  decide +kernel

private theorem filter_high25n47_width6part2 :
    width6part2.filter (checkHigh 2 5 47 []) =
      [1197,1323,1551] := by
  decide +kernel

private theorem filter_high25n47_width6part3 :
    width6part3.filter (checkHigh 2 5 47 []) =
      [] := by
  decide +kernel

private theorem filter_high25n47 :
    width6.filter (checkHigh 2 5 47 []) = high25n47 := by
  simp only [width6, List.filter_append,
    filter_high25n47_width6part0,
    filter_high25n47_width6part1,
    filter_high25n47_width6part2,
    filter_high25n47_width6part3]
  decide +kernel

theorem mem_high25n47 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 2 5 (decode 47,D) = true)
    (hl : Lead (decode 47,D)) : digitCode D ∈ high25n47 :=
  high_from_filter (ds := [])
    mem_width6 (by decide +kernel) filter_high25n47 hd ha hl

/-- Second masks retained by checkHigh for sizes 2 and 5 with first mask 220. -/
@[expose] def high25n220 : List ℕ :=
  [207,504,605,606,636,732,860,1181,1242,1260,1628]

private theorem filter_high25n220_width6part0 :
    width6part0.filter (checkHigh 2 5 220 []) =
      [207,504,605,606,636] := by
  decide +kernel

private theorem filter_high25n220_width6part1 :
    width6part1.filter (checkHigh 2 5 220 []) =
      [732,860] := by
  decide +kernel

private theorem filter_high25n220_width6part2 :
    width6part2.filter (checkHigh 2 5 220 []) =
      [1181,1242,1260] := by
  decide +kernel

private theorem filter_high25n220_width6part3 :
    width6part3.filter (checkHigh 2 5 220 []) =
      [1628] := by
  decide +kernel

private theorem filter_high25n220 :
    width6.filter (checkHigh 2 5 220 []) = high25n220 := by
  simp only [width6, List.filter_append,
    filter_high25n220_width6part0,
    filter_high25n220_width6part1,
    filter_high25n220_width6part2,
    filter_high25n220_width6part3]
  decide +kernel

theorem mem_high25n220 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 2 5 (decode 220,D) = true)
    (hl : Lead (decode 220,D)) : digitCode D ∈ high25n220 :=
  high_from_filter (ds := [])
    mem_width6 (by decide +kernel) filter_high25n220 hd ha hl

/-- Second masks retained by checkHigh for sizes 2 and 5 with first mask 234. -/
@[expose] def high25n234 : List ℕ :=
  [190,237,427,634,715,1482,1762]

private theorem filter_high25n234_width6part0 :
    width6part0.filter (checkHigh 2 5 234 []) =
      [190,237,427,634] := by
  decide +kernel

private theorem filter_high25n234_width6part1 :
    width6part1.filter (checkHigh 2 5 234 []) =
      [715] := by
  decide +kernel

private theorem filter_high25n234_width6part2 :
    width6part2.filter (checkHigh 2 5 234 []) =
      [1482] := by
  decide +kernel

private theorem filter_high25n234_width6part3 :
    width6part3.filter (checkHigh 2 5 234 []) =
      [1762] := by
  decide +kernel

private theorem filter_high25n234 :
    width6.filter (checkHigh 2 5 234 []) = high25n234 := by
  simp only [width6, List.filter_append,
    filter_high25n234_width6part0,
    filter_high25n234_width6part1,
    filter_high25n234_width6part2,
    filter_high25n234_width6part3]
  decide +kernel

theorem mem_high25n234 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 2 5 (decode 234,D) = true)
    (hl : Lead (decode 234,D)) : digitCode D ∈ high25n234 :=
  high_from_filter (ds := [])
    mem_width6 (by decide +kernel) filter_high25n234 hd ha hl

/-- Second masks retained by checkHigh for sizes 2 and 5 with first mask 241. -/
@[expose] def high25n241 : List ℕ :=
  [237,243,504,756,1139,1203,1266]

private theorem filter_high25n241_width6part0 :
    width6part0.filter (checkHigh 2 5 241 [⟨10,by decide⟩]) =
      [237,243,504] := by
  decide +kernel

private theorem filter_high25n241_width6part1 :
    width6part1.filter (checkHigh 2 5 241 [⟨10,by decide⟩]) =
      [756,1139] := by
  decide +kernel

private theorem filter_high25n241_width6part2 :
    width6part2.filter (checkHigh 2 5 241 [⟨10,by decide⟩]) =
      [1203,1266] := by
  decide +kernel

private theorem filter_high25n241_width6part3 :
    width6part3.filter (checkHigh 2 5 241 [⟨10,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high25n241 :
    width6.filter (checkHigh 2 5 241 [⟨10,by decide⟩]) = high25n241 := by
  simp only [width6, List.filter_append,
    filter_high25n241_width6part0,
    filter_high25n241_width6part1,
    filter_high25n241_width6part2,
    filter_high25n241_width6part3]
  decide +kernel

theorem mem_high25n241 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 2 5 (decode 241,D) = true)
    (hl : Lead (decode 241,D)) : digitCode D ∈ high25n241 :=
  high_from_filter (ds := [⟨10,by decide⟩])
    mem_width6 (by decide +kernel) filter_high25n241 hd ha hl

/-- Second masks retained by checkHigh for sizes 2 and 5 with first mask 361. -/
@[expose] def high25n361 : List ℕ :=
  [237,317,335,504,619,876,1386]

private theorem filter_high25n361_width6part0 :
    width6part0.filter (checkHigh 2 5 361 [⟨10,by decide⟩]) =
      [237,317,335,504,619] := by
  decide +kernel

private theorem filter_high25n361_width6part1 :
    width6part1.filter (checkHigh 2 5 361 [⟨10,by decide⟩]) =
      [876] := by
  decide +kernel

private theorem filter_high25n361_width6part2 :
    width6part2.filter (checkHigh 2 5 361 [⟨10,by decide⟩]) =
      [1386] := by
  decide +kernel

private theorem filter_high25n361_width6part3 :
    width6part3.filter (checkHigh 2 5 361 [⟨10,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high25n361 :
    width6.filter (checkHigh 2 5 361 [⟨10,by decide⟩]) = high25n361 := by
  simp only [width6, List.filter_append,
    filter_high25n361_width6part0,
    filter_high25n361_width6part1,
    filter_high25n361_width6part2,
    filter_high25n361_width6part3]
  decide +kernel

theorem mem_high25n361 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 2 5 (decode 361,D) = true)
    (hl : Lead (decode 361,D)) : digitCode D ∈ high25n361 :=
  high_from_filter (ds := [⟨10,by decide⟩])
    mem_width6 (by decide +kernel) filter_high25n361 hd ha hl

private theorem filter_high25n570_width6part0 :
    width6part0.filter (checkHigh 2 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) =
      [63,123,187,315,559,571,574] := by
  decide +kernel

private theorem filter_high25n570_width6part1 :
    width6part1.filter (checkHigh 2 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high25n570_width6part2 :
    width6part2.filter (checkHigh 2 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high25n570_width6part3 :
    width6part3.filter (checkHigh 2 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high25n570 :
    width6.filter (checkHigh 2 5 570
      [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩]) = high25n570 := by
  simp only [width6, List.filter_append,
    filter_high25n570_width6part0,
    filter_high25n570_width6part1,
    filter_high25n570_width6part2,
    filter_high25n570_width6part3]
  decide +kernel

theorem mem_high25n570 {D : Finset Key}
    (hd : D ∈ bunch (5+1)) (ha : acceptedHigh 2 5 (decode 570,D) = true)
    (hl : Lead (decode 570,D)) : digitCode D ∈ high25n570 :=
  high_from_filter (ds := [⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩,⟨9,by decide⟩])
    mem_width6 (by decide +kernel) filter_high25n570 hd ha hl

end Cyc22.Rect.Grading.Regular.Tide.Coast
