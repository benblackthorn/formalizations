module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project186

private def p : Plan where
  transform := Matrix.of
    ![![53642,4967,93133,5283,23580,53069,40174,40174],
      ![26360,1548,84907,67712,32561,45011,71367,7835],
      ![39564,48782,23404,95189,47241,59626,67337,30878],
      ![30421,44694,98529,31798,96600,92272,21104,21104],
      ![1218,54385,24262,46388,92945,51027,97750,61291],
      ![90971,97663,83833,75573,62269,40611,81139,81139],
      ![57718,55286,94328,61448,71455,9050,74406,74406],
      ![80,92639,97550,16573,73304,49298,46678,83137]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![39212,8075,76930,45793,11634],
       ![41342,34729,38938,75099,7803],
       ![50573,46364,5181,37132,6644],
       ![6645,31137,78119,40369,50574],
       ![27513,3020,76311,62641,61052],
       ![34696,76656,24493,38938,62274]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 152 else
    if x = 47 then 153 else
    if x = 60 then 154 else
    if x = 67 then 155 else
    if x = 102 then 156 else
    if x = 115 then 157 else
    if x = 122 then 158 else
    if x = 149 then 159 else
    if x = 156 then 160 else
    if x = 175 then 161 else 0

private theorem full (x : Fin 11) : p.longOK 93 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 93 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 93 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 93 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 93 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 93 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 93 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 93 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 93 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 93 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 93 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 93 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 93 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 93 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 93 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 93 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 93 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 93 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 93 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 93 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 93 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 93 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 93 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 93 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 93 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 93 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 93 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 93 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 93 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 93 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 93 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 93 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 93 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 93 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 93 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 93 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 93 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 93 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 93 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 93 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 93 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 93 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 93 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 93 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 93)).det = 0) :
    Has 93 0 r := by
  refine p.certifies 93 0 full tail ?_ r zero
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

end Project186

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
