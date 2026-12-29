module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project070

private def p : Plan where
  transform := Matrix.of
    ![![77249,70769,94212,75999,7624,77842,26393,21636],
      ![57367,90732,9792,36606,96966,31305,80581,79586],
      ![47508,67385,512,916,85671,2465,7892,91644],
      ![67854,71087,95466,86461,9721,38375,85116,7116],
      ![4851,75608,43823,83341,27521,3174,26220,5767],
      ![48385,80233,20346,56384,40203,31846,86432,27282],
      ![1555,97145,50217,52929,80982,60582,16428,5836],
      ![95196,46987,85596,7328,51276,54384,70902,61106]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![82672,47849,10681,90429,50260],
       ![93187,82872,70341,53870,29409],
       ![5701,68140,98949,40175,70079],
       ![33822,20518,59500,60257,31342],
       ![13872,85253,29197,60210,41310],
       ![24088,27100,13402,11863,80330]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 221 else 0

private theorem full (x : Fin 11) : p.longOK 35 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 35 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 35 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 35 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 35 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 35 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 35 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 35 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 35 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 35 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 35 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 35 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 35 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 35 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 35 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 35 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 35 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 35 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 35 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 35 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 35 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 35 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 35 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 35 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 35 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 35 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 35 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 35 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 35 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 35 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 35 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 35 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 35 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 35 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 35 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 35 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 35 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 35 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 35 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 35 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 35 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 35 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 35 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 35 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 35)).det = 0) :
    Has 35 0 r := by
  refine p.certifies 35 0 full tail ?_ r zero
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

end Project070

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
