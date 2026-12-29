module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project088

private def p : Plan where
  transform := Matrix.of
    ![![61315,28463,91981,75407,82820,78311,84355,72390],
      ![42687,22603,14532,94840,30783,89394,35944,42819],
      ![49496,14190,18008,49312,63784,83815,15992,98189],
      ![96480,34735,75461,80414,22595,98449,63691,86575],
      ![6882,52456,1802,50926,8426,47144,53364,11745],
      ![16567,36087,99900,38352,54660,19526,29301,69915],
      ![47489,44256,20493,94393,23920,13703,85801,91961],
      ![79049,67183,77787,16311,12985,69613,31516,26361]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![25207,20150,50186,3094,83501],
       ![18710,13938,55681,307,63305],
       ![26703,46277,95814,81923,17025],
       ![89036,62912,66615,49533,83167],
       ![71682,76181,71645,87153,14928],
       ![68634,80514,60022,77962,38046]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 230 else 0

private theorem full (x : Fin 11) : p.longOK 44 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 44 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 44 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 44 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 44 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 44 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 44 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 44 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 44 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 44 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 44 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 44 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 44 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 44 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 44 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 44 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 44 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 44 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 44 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 44 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 44 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 44 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 44 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 44 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 44 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 44 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 44 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 44 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 44 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 44 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 44 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 44 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 44 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 44 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 44 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 44 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 44 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 44 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 44 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 44 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 44 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 44 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 44 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 44 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 44)).det = 0) :
    Has 44 0 r := by
  refine p.certifies 44 0 full tail ?_ r zero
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

end Project088

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
