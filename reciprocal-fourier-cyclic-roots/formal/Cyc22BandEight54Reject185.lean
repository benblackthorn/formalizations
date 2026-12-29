module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project185

private def p : Plan where
  transform := Matrix.of
    ![![66625,5524,32792,79339,12061,28704,98602,4475],
      ![49210,94336,58577,68378,54401,80084,56654,54065],
      ![735,88873,93204,43677,25505,58878,98386,2275],
      ![24485,32403,96744,39256,59041,59392,61867,76845],
      ![35435,17732,50980,54338,62254,59272,96144,16277],
      ![33121,29585,12790,25914,54290,70082,3737,21576],
      ![55160,86248,75082,90088,97225,30622,79810,37267],
      ![35203,45263,79786,98965,35187,12930,4755,87193]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![92164,7404,13752,11808,56458],
       ![35841,94997,38420,68970,30277],
       ![22122,67590,39857,50113,92375],
       ![32024,93339,77531,72819,31877],
       ![82831,74177,39447,52755,32128],
       ![34990,62456,90965,43507,56857]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 92 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 92 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 92 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 92 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 92 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 92 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 92 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 92 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 92 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 92 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 92 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 92 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 92 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 92 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 92 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 92 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 92 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 92 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 92 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 92 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 92 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 92 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 92 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 92 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 92 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 92 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 92 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 92 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 92 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 92 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 92 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 92 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 92 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 92 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 92 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 92 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 92 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 92 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 92 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 92 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 92 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 92 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 92 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 92 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 92)).det = 0) :
    Has 92 1 r := by
  refine p.certifies 92 1 full tail ?_ r zero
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

end Project185

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
