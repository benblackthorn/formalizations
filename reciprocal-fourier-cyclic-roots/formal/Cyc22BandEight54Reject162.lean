module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project162

private def p : Plan where
  transform := Matrix.of
    ![![66016,99939,64676,69780,45624,98703,45700,1650],
      ![65325,74301,10032,25199,83935,53055,84127,21619],
      ![3222,53505,71773,71317,47429,77942,35117,34196],
      ![15424,72228,53501,33686,22994,20278,35038,42526],
      ![22751,97374,31973,34290,2441,5048,71961,11828],
      ![31237,43661,16282,17203,18365,5501,99846,21401],
      ![22294,75419,84237,5145,96937,62946,49178,71917],
      ![73705,83519,67490,43353,82239,76491,78988,94836]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![95867,17266,31962,28907,30020],
       ![24518,11719,67564,5590,64705],
       ![85498,27797,31704,1095,83956],
       ![26648,73119,28706,22042,70394],
       ![85746,51289,40538,44414,64217],
       ![31974,89995,51237,75159,13531]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 272 else 0

private theorem full (x : Fin 11) : p.longOK 81 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 81 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 81 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 81 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 81 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 81 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 81 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 81 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 81 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 81 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 81 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 81 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 81 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 81 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 81 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 81 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 81 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 81 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 81 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 81 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 81 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 81 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 81 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 81 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 81 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 81 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 81 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 81 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 81 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 81 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 81 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 81 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 81 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 81 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 81 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 81 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 81 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 81 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 81 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 81 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 81 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 81 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 81 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 81 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 81)).det = 0) :
    Has 81 0 r := by
  refine p.certifies 81 0 full tail ?_ r zero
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

end Project162

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
