module

public import Cyc22TideMasks

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast

open Shared93 Keel.Pair

/-- Second masks retained by checkHigh for sizes 2 and 3 with first mask 52. -/
@[expose] def high23n52 : List ℕ :=
  [30,101,212,294,305,556,1200,1556]

private theorem filter_high23n52_width4part0 :
    width4part0.filter (checkHigh 2 3 52 []) =
      [30,101,212,294,305] := by
  decide +kernel

private theorem filter_high23n52_width4part1 :
    width4part1.filter (checkHigh 2 3 52 []) =
      [556] := by
  decide +kernel

private theorem filter_high23n52_width4part2 :
    width4part2.filter (checkHigh 2 3 52 []) =
      [1200,1556] := by
  decide +kernel

private theorem filter_high23n52 :
    width4.filter (checkHigh 2 3 52 []) = high23n52 := by
  simp only [width4, List.filter_append,
    filter_high23n52_width4part0,
    filter_high23n52_width4part1,
    filter_high23n52_width4part2]
  decide +kernel

theorem mem_high23n52 {D : Finset Key}
    (hd : D ∈ bunch (3+1)) (ha : acceptedHigh 2 3 (decode 52,D) = true)
    (hl : Lead (decode 52,D)) : digitCode D ∈ high23n52 :=
  high_from_filter (ds := [])
    mem_width4 (by decide +kernel) filter_high23n52 hd ha hl

/-- Second masks retained by checkHigh for sizes 2 and 3 with first mask 97. -/
@[expose] def high23n97 : List ℕ :=
  [75,240,325,360,612,1122]

private theorem filter_high23n97_width4part0 :
    width4part0.filter (checkHigh 2 3 97 [⟨10,by decide⟩]) =
      [75,240,325,360] := by
  decide +kernel

private theorem filter_high23n97_width4part1 :
    width4part1.filter (checkHigh 2 3 97 [⟨10,by decide⟩]) =
      [612] := by
  decide +kernel

private theorem filter_high23n97_width4part2 :
    width4part2.filter (checkHigh 2 3 97 [⟨10,by decide⟩]) =
      [1122] := by
  decide +kernel

private theorem filter_high23n97 :
    width4.filter (checkHigh 2 3 97 [⟨10,by decide⟩]) = high23n97 := by
  simp only [width4, List.filter_append,
    filter_high23n97_width4part0,
    filter_high23n97_width4part1,
    filter_high23n97_width4part2]
  decide +kernel

theorem mem_high23n97 {D : Finset Key}
    (hd : D ∈ bunch (3+1)) (ha : acceptedHigh 2 3 (decode 97,D) = true)
    (hl : Lead (decode 97,D)) : digitCode D ∈ high23n97 :=
  high_from_filter (ds := [⟨10,by decide⟩])
    mem_width4 (by decide +kernel) filter_high23n97 hd ha hl

end Cyc22.Rect.Grading.Regular.Tide.Coast
