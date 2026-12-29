module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project102

private def p : Plan where
  transform := Matrix.of
    ![![4901,46681,49801,29411,32715,4801,97641,22459],
      ![84268,78184,40687,27020,58752,59837,93740,17168],
      ![24028,87341,70954,55079,57982,6170,46361,15992],
      ![36790,87767,38540,88472,50533,79179,62231,44372],
      ![7932,59823,34555,55230,51162,8063,7255,43273],
      ![43382,37914,42118,61299,46966,77919,61271,85752],
      ![68040,54012,20644,43361,78475,70865,10237,30366],
      ![30633,48233,2674,40092,23379,93130,21228,40591]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![28107,44606,21299,66407,60210],
       ![1066,6925,45507,32804,76081],
       ![74496,45556,72187,10628,11294],
       ![6442,49910,74124,44625,83457],
       ![32566,11550,1404,90745,21821],
       ![57304,41434,85451,54763,47109]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 237 else 0

private theorem full (x : Fin 11) : p.longOK 51 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 51 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 51 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 51 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 51 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 51 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 51 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 51 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 51 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 51 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 51 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 51 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 51 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 51 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 51 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 51 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 51 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 51 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 51 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 51 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 51 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 51 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 51 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 51 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 51 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 51 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 51 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 51 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 51 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 51 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 51 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 51 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 51 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 51 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 51 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 51 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 51 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 51 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 51 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 51 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 51 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 51 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 51 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 51 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 51)).det = 0) :
    Has 51 0 r := by
  refine p.certifies 51 0 full tail ?_ r zero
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

end Project102

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
