module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project038

private def p : Plan where
  transform := Matrix.of
    ![![35888,27470,13702,64144,29997,51800,6701,70272],
      ![37639,48356,16954,46674,61508,48945,64854,75034],
      ![10415,86565,14510,80061,97361,75895,95556,39592],
      ![66045,37591,54825,9103,11116,73338,32871,15084],
      ![62488,66617,63657,29731,78347,83636,68191,47288],
      ![90571,8210,35033,1382,77529,49241,48812,89186],
      ![61823,36994,36776,24321,88444,49417,59636,42553],
      ![35096,88161,64516,44557,55653,67683,23343,20955]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![35024,23543,51035,72605,80251],
       ![2099,55059,27927,67318,72105],
       ![37711,3950,89187,52509,28220],
       ![56662,91711,77851,42522,64031],
       ![19131,5810,39153,14738,25745],
       ![44158,22105,65550,55927,59614]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 205 else 0

private theorem full (x : Fin 11) : p.longOK 19 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 19 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 19 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 19 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 19 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 19 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 19 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 19 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 19 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 19 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 19 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 19 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 19 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 19 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 19 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 19 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 19 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 19 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 19 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 19 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 19 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 19 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 19 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 19 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 19 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 19 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 19 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 19 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 19 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 19 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 19 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 19 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 19 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 19 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 19 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 19 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 19 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 19 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 19 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 19 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 19 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 19 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 19 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 19 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 19)).det = 0) :
    Has 19 0 r := by
  refine p.certifies 19 0 full tail ?_ r zero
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

end Project038

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
