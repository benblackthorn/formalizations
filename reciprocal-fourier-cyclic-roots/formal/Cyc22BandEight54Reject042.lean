module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project042

private def p : Plan where
  transform := Matrix.of
    ![![4195,3338,81036,9838,94771,27993,28352,50451],
      ![12287,27722,32492,60709,36187,45657,59922,24997],
      ![41263,89073,6488,69706,45283,98864,96507,52771],
      ![92242,79849,79966,59729,23741,77464,15201,71763],
      ![74656,68179,48145,79970,30256,79670,19043,45],
      ![5223,74771,57958,88199,21372,60978,72028,19435],
      ![95189,16798,98187,72400,61830,57335,27971,70245],
      ![74910,40234,95683,59404,86524,51994,80940,10266]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![33860,17342,13127,43247,48836],
       ![35286,7133,82171,67308,55391],
       ![41177,97437,29943,32729,24532],
       ![81859,18652,15903,14589,59136],
       ![28211,58116,61969,99336,14863],
       ![25733,38019,88336,50990,39794]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 207 else 0

private theorem full (x : Fin 11) : p.longOK 21 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 21 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 21 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 21 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 21 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 21 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 21 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 21 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 21 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 21 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 21 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 21 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 21 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 21 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 21 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 21 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 21 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 21 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 21 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 21 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 21 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 21 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 21 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 21 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 21 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 21 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 21 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 21 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 21 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 21 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 21 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 21 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 21 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 21 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 21 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 21 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 21 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 21 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 21 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 21 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 21 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 21 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 21 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 21 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 21)).det = 0) :
    Has 21 0 r := by
  refine p.certifies 21 0 full tail ?_ r zero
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

end Project042

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
