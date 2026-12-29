module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project149

private def p : Plan where
  transform := Matrix.of
    ![![66184,55142,79387,44797,4050,94123,8498,95514],
      ![16276,83536,3412,46383,10398,9153,28026,9068],
      ![30707,66016,50844,66189,77725,37017,56423,45522],
      ![30540,54126,27751,53560,94307,64806,38356,34619],
      ![72822,10670,2774,52789,23526,45043,85376,20489],
      ![3199,21248,72694,53756,77196,69798,8645,51262],
      ![31255,44688,27679,68057,90887,20481,68098,39539],
      ![48991,64538,35432,14433,21875,59543,6551,3960]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![58189,58067,95260,95781,69082],
       ![66833,36660,1079,25494,68266],
       ![54186,47798,24580,43362,32540],
       ![92788,40525,61654,44961,14443],
       ![26543,94467,50712,5642,25110],
       ![1433,22455,66687,84732,90531]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 402 then 264 else 0

private theorem full (x : Fin 11) : p.longOK 74 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 74 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 74 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 74 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 74 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 74 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 74 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 74 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 74 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 74 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 74 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 74 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 74 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 74 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 74 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 74 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 74 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 74 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 74 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 74 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 74 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 74 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 74 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 74 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 74 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 74 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 74 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 74 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 74 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 74 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 74 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 74 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 74 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 74 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 74 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 74 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 74 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 74 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 74 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 74 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 74 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 74 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 74 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 74 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 74)).det = 0) :
    Has 74 1 r := by
  refine p.certifies 74 1 full tail ?_ r zero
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

end Project149

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
