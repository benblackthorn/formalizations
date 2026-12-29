module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project177

private def p : Plan where
  transform := Matrix.of
    ![![17082,59095,69389,69684,77845,48950,32597,72456],
      ![98903,70836,56467,69677,70067,12784,30178,71767],
      ![22832,98843,25426,39090,73274,68881,12593,38511],
      ![94697,70157,77204,32154,46378,34307,81658,18743],
      ![27534,19855,2863,54860,20598,58750,47626,51563],
      ![70593,79257,89738,15727,20880,18908,79237,44731],
      ![13590,21228,73885,19433,83838,23781,27933,94668],
      ![54734,80684,4992,99339,7084,33612,88142,7525]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![41378,93508,70438,19151,43576],
       ![79608,82290,89573,81841,98508],
       ![48622,35804,30537,71650,76142],
       ![12028,29458,55647,81816,98697],
       ![81038,86557,32537,81605,78094],
       ![37298,72346,21240,63900,4946]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 88 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 88 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 88 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 88 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 88 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 88 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 88 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 88 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 88 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 88 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 88 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 88 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 88 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 88 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 88 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 88 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 88 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 88 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 88 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 88 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 88 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 88 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 88 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 88 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 88 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 88 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 88 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 88 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 88 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 88 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 88 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 88 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 88 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 88 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 88 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 88 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 88 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 88 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 88 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 88 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 88 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 88 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 88 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 88 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 88)).det = 0) :
    Has 88 1 r := by
  refine p.certifies 88 1 full tail ?_ r zero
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

end Project177

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
