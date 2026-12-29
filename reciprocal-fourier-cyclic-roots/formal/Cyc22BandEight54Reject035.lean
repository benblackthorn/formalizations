module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project035

private def p : Plan where
  transform := Matrix.of
    ![![59161,24445,87515,46124,25601,88812,68356,99942],
      ![4344,8383,36301,62021,89682,28782,79101,91350],
      ![99241,21508,19892,34353,32408,19764,87066,85732],
      ![45193,96874,90918,93733,55316,132,255,17543],
      ![5571,32295,22322,87378,86373,34364,3371,28299],
      ![45832,42955,62189,25931,77219,78744,97046,70039],
      ![9810,20672,59860,60039,94132,83053,46445,25953],
      ![30822,52841,20967,90376,39224,66313,18324,81097]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![54600,92052,5509,85269,74182],
       ![724,73598,32449,2569,3195],
       ![32311,63428,48525,38771,54868],
       ![94721,22893,58622,2795,19248],
       ![36958,90569,14674,99360,41349],
       ![31492,26345,2957,78617,88768]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 17 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 17 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 17 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 17 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 17 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 17 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 17 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 17 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 17 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 17 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 17 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 17 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 17 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 17 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 17 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 17 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 17 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 17 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 17 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 17 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 17 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 17 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 17 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 17 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 17 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 17 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 17 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 17 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 17 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 17 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 17 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 17 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 17 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 17 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 17 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 17 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 17 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 17 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 17 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 17 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 17 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 17 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 17 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 17 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 17)).det = 0) :
    Has 17 1 r := by
  refine p.certifies 17 1 full tail ?_ r zero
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

end Project035

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
