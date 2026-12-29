module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project156

private def p : Plan where
  transform := Matrix.of
    ![![30331,14916,17481,61844,25959,83338,29544,37649],
      ![27002,36349,88969,48638,11176,26544,39984,45615],
      ![16539,82605,98442,77152,28358,97852,80046,25207],
      ![76115,66112,95081,12348,34498,42244,50408,91511],
      ![3183,87342,95610,79625,12177,55916,97067,24962],
      ![49827,88434,56382,61869,89169,10764,40498,94437],
      ![64675,71325,21080,82611,29308,58099,59379,51530],
      ![32302,52872,26910,75868,69328,25207,3038,29053]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![43293,65415,14333,80862,27356],
       ![48165,1241,88865,79394,37335],
       ![49708,5678,43645,90804,58208],
       ![47761,31085,15166,54669,46125],
       ![54321,37753,17258,74967,74985],
       ![91737,19661,72514,95214,89919]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 269 else 0

private theorem full (x : Fin 11) : p.longOK 78 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 78 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 78 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 78 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 78 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 78 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 78 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 78 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 78 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 78 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 78 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 78 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 78 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 78 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 78 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 78 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 78 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 78 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 78 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 78 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 78 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 78 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 78 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 78 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 78 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 78 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 78 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 78 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 78 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 78 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 78 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 78 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 78 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 78 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 78 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 78 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 78 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 78 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 78 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 78 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 78 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 78 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 78 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 78 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 78)).det = 0) :
    Has 78 0 r := by
  refine p.certifies 78 0 full tail ?_ r zero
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

end Project156

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
