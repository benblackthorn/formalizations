module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project080

private def p : Plan where
  transform := Matrix.of
    ![![57582,92130,34972,78990,94442,54740,40231,99137],
      ![36667,24813,41840,57045,77363,21839,57834,94594],
      ![66020,43962,57484,73428,16008,36974,9947,72853],
      ![89709,39077,65686,90510,12169,36434,91970,33389],
      ![18716,20783,61015,90243,73964,39576,3291,87271],
      ![3104,83016,24513,57833,39684,2095,57322,492],
      ![73202,12090,67948,27818,65181,78569,25991,60786],
      ![54965,84093,46506,24088,21153,29746,13387,51433]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![82528,96003,85374,77648,54935],
       ![81824,27093,60653,18352,46556],
       ![28814,15865,54993,33791,58117],
       ![13738,32613,24537,48383,57282],
       ![72348,38282,22190,33496,93515],
       ![20720,90116,52225,88302,89558]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 226 else 0

private theorem full (x : Fin 11) : p.longOK 40 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 40 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 40 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 40 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 40 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 40 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 40 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 40 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 40 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 40 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 40 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 40 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 40 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 40 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 40 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 40 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 40 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 40 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 40 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 40 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 40 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 40 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 40 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 40 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 40 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 40 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 40 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 40 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 40 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 40 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 40 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 40 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 40 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 40 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 40 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 40 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 40 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 40 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 40 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 40 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 40 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 40 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 40 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 40 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 40)).det = 0) :
    Has 40 0 r := by
  refine p.certifies 40 0 full tail ?_ r zero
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

end Project080

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
