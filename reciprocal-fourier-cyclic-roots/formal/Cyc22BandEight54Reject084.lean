module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project084

private def p : Plan where
  transform := Matrix.of
    ![![81734,26998,87890,52560,85511,86771,80218,9273],
      ![14207,42712,13839,61788,55016,69576,35065,72916],
      ![33924,46223,9652,11394,31689,15819,60673,82596],
      ![20122,84049,88601,74240,27766,77812,24026,35197],
      ![82901,3071,5429,13950,68420,95776,55085,66520],
      ![15867,27858,24634,43998,12529,51716,45946,91081],
      ![45298,68612,7158,33422,81604,36722,66059,95888],
      ![5921,450,62770,8621,37429,65763,32892,46484]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![68344,71475,19918,13842,99867],
       ![5943,43674,31792,13371,54553],
       ![73569,27372,11920,92215,3691],
       ![69528,72967,19219,97465,98050],
       ![19312,40592,51328,8484,62617],
       ![63276,43892,65804,74595,81185]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 228 else 0

private theorem full (x : Fin 11) : p.longOK 42 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 42 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 42 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 42 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 42 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 42 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 42 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 42 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 42 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 42 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 42 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 42 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 42 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 42 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 42 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 42 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 42 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 42 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 42 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 42 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 42 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 42 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 42 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 42 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 42 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 42 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 42 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 42 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 42 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 42 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 42 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 42 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 42 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 42 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 42 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 42 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 42 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 42 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 42 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 42 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 42 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 42 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 42 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 42 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 42)).det = 0) :
    Has 42 0 r := by
  refine p.certifies 42 0 full tail ?_ r zero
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

end Project084

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
