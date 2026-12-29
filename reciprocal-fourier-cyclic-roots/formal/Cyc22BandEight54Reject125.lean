module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project125

private def p : Plan where
  transform := Matrix.of
    ![![83643,88899,47644,5263,6908,74298,69602,88457],
      ![93833,85275,83210,63246,64842,89477,42498,58449],
      ![38006,62884,40015,96018,50836,69085,73434,45249],
      ![64433,26840,13531,75600,44383,78820,75227,70740],
      ![45658,64604,72041,11609,82136,37449,48029,90578],
      ![96548,71323,53073,74462,71486,96000,71970,98931],
      ![25025,30900,58585,60778,76193,17983,2889,30627],
      ![52810,69230,31865,12988,3180,36843,16315,16924]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![23109,29388,19183,40934,15451],
       ![6583,72774,77282,15720,16538],
       ![54970,60862,43463,25298,55485],
       ![86163,27125,17317,4252,56529],
       ![97843,10178,34739,34822,12154],
       ![33587,10361,520,6672,47401]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 62 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 62 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 62 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 62 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 62 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 62 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 62 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 62 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 62 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 62 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 62 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 62 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 62 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 62 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 62 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 62 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 62 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 62 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 62 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 62 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 62 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 62 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 62 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 62 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 62 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 62 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 62 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 62 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 62 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 62 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 62 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 62 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 62 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 62 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 62 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 62 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 62 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 62 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 62 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 62 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 62 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 62 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 62 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 62 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 62)).det = 0) :
    Has 62 1 r := by
  refine p.certifies 62 1 full tail ?_ r zero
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

end Project125

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
