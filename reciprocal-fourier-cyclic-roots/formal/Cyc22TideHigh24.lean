module

public import Cyc22TideMasks

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast

open Shared93 Keel.Pair

/-- Second masks retained by checkHigh for sizes 2 and 4 with first mask 46. -/
@[expose] def high24n46 : List ℕ :=
  [110,158,302,334,358,362,364,527,682,1580]

private theorem filter_high24n46_width5part0 :
    width5part0.filter (checkHigh 2 4 46 []) =
      [110,158,302,334,358,362,364] := by
  decide +kernel

private theorem filter_high24n46_width5part1 :
    width5part1.filter (checkHigh 2 4 46 []) =
      [527,682] := by
  decide +kernel

private theorem filter_high24n46_width5part2 :
    width5part2.filter (checkHigh 2 4 46 []) =
      [] := by
  decide +kernel

private theorem filter_high24n46_width5part3 :
    width5part3.filter (checkHigh 2 4 46 []) =
      [1580] := by
  decide +kernel

private theorem filter_high24n46 :
    width5.filter (checkHigh 2 4 46 []) = high24n46 := by
  simp only [width5, List.filter_append,
    filter_high24n46_width5part0,
    filter_high24n46_width5part1,
    filter_high24n46_width5part2,
    filter_high24n46_width5part3]
  decide +kernel

theorem mem_high24n46 {D : Finset Key}
    (hd : D ∈ bunch (4+1)) (ha : acceptedHigh 2 4 (decode 46,D) = true)
    (hl : Lead (decode 46,D)) : digitCode D ∈ high24n46 :=
  high_from_filter (ds := [])
    mem_width5 (by decide +kernel) filter_high24n46 hd ha hl

/-- Second masks retained by checkHigh for sizes 2 and 4 with first mask 53. -/
@[expose] def high24n53 : List ℕ :=
  [151,188,241,566,569,789,1063]

private theorem filter_high24n53_width5part0 :
    width5part0.filter (checkHigh 2 4 53 []) =
      [151,188,241] := by
  decide +kernel

private theorem filter_high24n53_width5part1 :
    width5part1.filter (checkHigh 2 4 53 []) =
      [566,569,789] := by
  decide +kernel

private theorem filter_high24n53_width5part2 :
    width5part2.filter (checkHigh 2 4 53 []) =
      [1063] := by
  decide +kernel

private theorem filter_high24n53_width5part3 :
    width5part3.filter (checkHigh 2 4 53 []) =
      [] := by
  decide +kernel

private theorem filter_high24n53 :
    width5.filter (checkHigh 2 4 53 []) = high24n53 := by
  simp only [width5, List.filter_append,
    filter_high24n53_width5part0,
    filter_high24n53_width5part1,
    filter_high24n53_width5part2,
    filter_high24n53_width5part3]
  decide +kernel

theorem mem_high24n53 {D : Finset Key}
    (hd : D ∈ bunch (4+1)) (ha : acceptedHigh 2 4 (decode 53,D) = true)
    (hl : Lead (decode 53,D)) : digitCode D ∈ high24n53 :=
  high_from_filter (ds := [])
    mem_width5 (by decide +kernel) filter_high24n53 hd ha hl

/-- Second masks retained by checkHigh for sizes 2 and 4 with first mask 240. -/
@[expose] def high24n240 : List ℕ :=
  [234,244,628,692]

private theorem filter_high24n240_width5part0 :
    width5part0.filter (checkHigh 2 4 240 [⟨10,by decide⟩]) =
      [234,244] := by
  decide +kernel

private theorem filter_high24n240_width5part1 :
    width5part1.filter (checkHigh 2 4 240 [⟨10,by decide⟩]) =
      [628,692] := by
  decide +kernel

private theorem filter_high24n240_width5part2 :
    width5part2.filter (checkHigh 2 4 240 [⟨10,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high24n240_width5part3 :
    width5part3.filter (checkHigh 2 4 240 [⟨10,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high24n240 :
    width5.filter (checkHigh 2 4 240 [⟨10,by decide⟩]) = high24n240 := by
  simp only [width5, List.filter_append,
    filter_high24n240_width5part0,
    filter_high24n240_width5part1,
    filter_high24n240_width5part2,
    filter_high24n240_width5part3]
  decide +kernel

theorem mem_high24n240 {D : Finset Key}
    (hd : D ∈ bunch (4+1)) (ha : acceptedHigh 2 4 (decode 240,D) = true)
    (hl : Lead (decode 240,D)) : digitCode D ∈ high24n240 :=
  high_from_filter (ds := [⟨10,by decide⟩])
    mem_width5 (by decide +kernel) filter_high24n240 hd ha hl

/-- Second masks retained by checkHigh for sizes 2 and 4 with first mask 360. -/
@[expose] def high24n360 : List ℕ :=
  [122,302,460]

private theorem filter_high24n360_width5part0 :
    width5part0.filter (checkHigh 2 4 360 [⟨10,by decide⟩]) =
      [122,302] := by
  decide +kernel

private theorem filter_high24n360_width5part1 :
    width5part1.filter (checkHigh 2 4 360 [⟨10,by decide⟩]) =
      [460] := by
  decide +kernel

private theorem filter_high24n360_width5part2 :
    width5part2.filter (checkHigh 2 4 360 [⟨10,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high24n360_width5part3 :
    width5part3.filter (checkHigh 2 4 360 [⟨10,by decide⟩]) =
      [] := by
  decide +kernel

private theorem filter_high24n360 :
    width5.filter (checkHigh 2 4 360 [⟨10,by decide⟩]) = high24n360 := by
  simp only [width5, List.filter_append,
    filter_high24n360_width5part0,
    filter_high24n360_width5part1,
    filter_high24n360_width5part2,
    filter_high24n360_width5part3]
  decide +kernel

theorem mem_high24n360 {D : Finset Key}
    (hd : D ∈ bunch (4+1)) (ha : acceptedHigh 2 4 (decode 360,D) = true)
    (hl : Lead (decode 360,D)) : digitCode D ∈ high24n360 :=
  high_from_filter (ds := [⟨10,by decide⟩])
    mem_width5 (by decide +kernel) filter_high24n360 hd ha hl

end Cyc22.Rect.Grading.Regular.Tide.Coast
