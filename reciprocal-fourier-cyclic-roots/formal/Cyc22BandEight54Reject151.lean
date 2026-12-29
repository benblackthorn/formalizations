module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project151

private def p : Plan where
  transform := Matrix.of
    ![![94705,94560,30922,52596,19141,95349,74941,89879],
      ![74436,32608,57159,6722,10599,89910,54167,45764],
      ![79477,82013,45444,95897,38099,8783,30875,20494],
      ![10543,53168,34520,1326,22444,31227,92401,12708],
      ![97959,14623,9803,43192,96064,70393,54877,1029],
      ![7134,17695,321,35308,83463,88809,65836,59388],
      ![73387,62818,99335,77983,96086,41364,78894,89301],
      ![62315,42479,22469,86940,34068,74120,47964,81401]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![46122,50507,30372,88356,19535],
       ![16447,87260,56113,81712,50606],
       ![63212,49449,41324,90757,18313],
       ![17309,65799,89788,24491,62208],
       ![22732,40245,67075,45793,88564],
       ![34159,6712,15300,68854,60746]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 402 then 265 else 0

private theorem full (x : Fin 11) : p.longOK 75 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 75 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 75 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 75 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 75 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 75 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 75 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 75 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 75 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 75 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 75 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 75 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 75 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 75 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 75 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 75 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 75 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 75 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 75 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 75 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 75 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 75 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 75 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 75 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 75 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 75 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 75 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 75 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 75 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 75 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 75 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 75 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 75 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 75 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 75 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 75 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 75 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 75 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 75 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 75 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 75 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 75 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 75 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 75 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 75)).det = 0) :
    Has 75 1 r := by
  refine p.certifies 75 1 full tail ?_ r zero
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

end Project151

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
