module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project176

private def p : Plan where
  transform := Matrix.of
    ![![51660,29339,67040,44397,57860,51161,73286,82251],
      ![73988,38846,14698,79902,35663,81544,56523,68696],
      ![80609,12472,68431,63183,42123,82969,20036,1154],
      ![43721,19334,49813,12500,64336,34304,50137,47881],
      ![99831,4431,5953,2755,27189,41875,18420,81128],
      ![82393,82689,28492,99899,11168,99457,83756,62058],
      ![53413,74366,82747,33049,74246,43126,4145,52890],
      ![14341,38496,82790,64279,87379,65519,93661,3906]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![18571,58606,50335,24618,68923],
       ![59901,31342,60159,45020,82324],
       ![47544,35965,6745,28167,74521],
       ![43374,79317,41039,3475,71813],
       ![923,75797,82377,99735,34890],
       ![29668,18945,59317,98957,67492]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 280 else 0

private theorem full (x : Fin 11) : p.longOK 88 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 88 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 88 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 88 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 88 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 88 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 88 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 88 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 88 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 88 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 88 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 88 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 88 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 88 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 88 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 88 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 88 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 88 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 88 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 88 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 88 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 88 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 88 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 88 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 88 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 88 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 88 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 88 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 88 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 88 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 88 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 88 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 88 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 88 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 88 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 88 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 88 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 88 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 88 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 88 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 88 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 88 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 88 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 88 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 88)).det = 0) :
    Has 88 0 r := by
  refine p.certifies 88 0 full tail ?_ r zero
  intro b
  fin_cases b
  · exact b00
  · exact b01
  · exact b02
  · exact b03
  · exact b04
  · exact b05
  · exact b06
  · exact b07
  · exact b08
  · exact b09
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b28
  · exact b29
  · exact b30
  · exact b31
  · exact b32
  · exact b33
  · exact b34
  · exact b35
  · exact b36
  · exact b37
  · exact b38
  · exact b39
  · exact b40
  · exact b41

end Project176

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
