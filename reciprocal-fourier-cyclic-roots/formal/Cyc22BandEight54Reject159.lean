module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project159

private def p : Plan where
  transform := Matrix.of
    ![![16287,94283,339,55282,23613,91260,10357,88187],
      ![13946,71434,54543,26585,41232,44846,21508,41395],
      ![80206,7308,77268,15212,84489,26289,36951,1261],
      ![53733,9258,58564,37744,24354,68998,94916,19739],
      ![60656,16958,94094,7910,76926,4710,11717,40134],
      ![9191,28991,61637,43893,35896,97036,32492,50080],
      ![77052,95754,89818,50000,97923,18553,83828,8193],
      ![88894,75978,63692,63347,15531,48272,8204,50984]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![59432,80446,19563,41420,17249],
       ![71889,6963,79409,98783,29039],
       ![27119,9974,14551,21118,14095],
       ![66429,88435,30542,56874,35607],
       ![8497,45711,52358,20417,76927],
       ![33885,54999,38682,48379,73322]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 79 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 79 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 79 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 79 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 79 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 79 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 79 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 79 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 79 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 79 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 79 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 79 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 79 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 79 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 79 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 79 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 79 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 79 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 79 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 79 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 79 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 79 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 79 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 79 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 79 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 79 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 79 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 79 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 79 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 79 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 79 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 79 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 79 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 79 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 79 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 79 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 79 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 79 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 79 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 79 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 79 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 79 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 79 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 79 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 79)).det = 0) :
    Has 79 1 r := by
  refine p.certifies 79 1 full tail ?_ r zero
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

end Project159

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
