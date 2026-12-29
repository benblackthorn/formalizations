module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project032

private def p : Plan where
  transform := Matrix.of
    ![![26005,96650,32301,30043,38199,16115,89787,70865],
      ![31165,34911,87446,40897,19939,7074,6032,72509],
      ![45897,24924,15908,74755,94666,89879,30366,23569],
      ![46920,43497,64327,54287,47178,36919,73797,33039],
      ![13945,73190,31678,70755,68390,96839,29694,15473],
      ![72199,8183,11235,72198,11328,40603,14510,69717],
      ![61422,397,68284,75013,17529,31453,38546,7329],
      ![2421,18221,88785,82007,2744,81082,17241,7472]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![62965,89758,80280,65475,11284],
       ![23517,12210,21096,30865,70652],
       ![56104,87754,85679,17955,37560],
       ![51846,69493,88171,21156,77065],
       ![16291,94020,88371,72738,36049],
       ![75331,9977,91704,22292,87587]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 202 else 0

private theorem full (x : Fin 11) : p.longOK 16 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 16 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 16 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 16 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 16 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 16 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 16 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 16 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 16 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 16 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 16 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 16 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 16 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 16 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 16 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 16 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 16 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 16 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 16 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 16 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 16 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 16 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 16 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 16 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 16 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 16 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 16 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 16 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 16 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 16 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 16 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 16 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 16 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 16 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 16 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 16 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 16 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 16 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 16 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 16 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 16 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 16 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 16 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 16 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 16)).det = 0) :
    Has 16 0 r := by
  refine p.certifies 16 0 full tail ?_ r zero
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

end Project032

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
