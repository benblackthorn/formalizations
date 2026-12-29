module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project143

private def p : Plan where
  transform := Matrix.of
    ![![49806,15885,57082,49581,12083,57877,46591,20470],
      ![76921,79651,25718,41225,69931,5090,78086,56475],
      ![39322,20089,10791,77055,44678,43592,37498,13374],
      ![63672,10685,88270,96175,31142,8705,56667,63270],
      ![56121,91625,76710,97674,52372,61565,69170,400],
      ![99467,93339,57939,44027,32556,38721,50679,25569],
      ![51582,76402,82064,81358,1344,27457,4956,78093],
      ![63065,12288,1390,12860,55867,56966,56317,42322]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![92787,11084,20730,58450,70324],
       ![79260,9107,40795,31569,4343],
       ![32404,8038,54261,1806,31261],
       ![2323,10841,37095,17073,3466],
       ![1851,72595,37285,50133,76768],
       ![91347,88316,9815,40950,13819]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 149 then 259 else
    if x = 269 then 260 else 0

private theorem full (x : Fin 11) : p.longOK 71 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 71 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 71 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 71 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 71 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 71 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 71 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 71 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 71 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 71 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 71 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 71 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 71 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 71 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 71 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 71 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 71 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 71 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 71 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 71 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 71 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 71 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 71 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 71 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 71 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 71 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 71 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 71 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 71 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 71 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 71 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 71 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 71 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 71 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 71 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 71 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 71 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 71 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 71 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 71 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 71 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 71 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 71 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 71 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 71)).det = 0) :
    Has 71 1 r := by
  refine p.certifies 71 1 full tail ?_ r zero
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

end Project143

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
