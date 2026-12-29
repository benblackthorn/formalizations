module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project158

private def p : Plan where
  transform := Matrix.of
    ![![65263,71417,73986,27249,58510,86199,19203,91032],
      ![54149,72226,23970,3656,87265,45644,73478,22153],
      ![35314,68918,47721,90852,9538,28709,77087,46556],
      ![95252,87412,54305,78225,44669,89426,30214,40241],
      ![45234,81453,60873,74418,82039,908,48278,94848],
      ![7302,8616,56654,28394,19908,71102,12085,37687],
      ![37718,80481,28998,90103,51299,89124,52221,47263],
      ![59733,29432,53457,7067,46736,88843,87398,20184]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![17576,19381,7837,44551,4428],
       ![11674,71526,18434,21845,97783],
       ![11877,96048,18255,26458,60827],
       ![47263,79581,46956,65632,81484],
       ![6384,68662,54515,37740,62009],
       ![2835,60829,23650,22425,95942]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 270 else 0

private theorem full (x : Fin 11) : p.longOK 79 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 79 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 79 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 79 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 79 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 79 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 79 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 79 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 79 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 79 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 79 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 79 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 79 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 79 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 79 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 79 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 79 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 79 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 79 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 79 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 79 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 79 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 79 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 79 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 79 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 79 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 79 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 79 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 79 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 79 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 79 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 79 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 79 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 79 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 79 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 79 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 79 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 79 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 79 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 79 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 79 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 79 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 79 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 79 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 79)).det = 0) :
    Has 79 0 r := by
  refine p.certifies 79 0 full tail ?_ r zero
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

end Project158

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
