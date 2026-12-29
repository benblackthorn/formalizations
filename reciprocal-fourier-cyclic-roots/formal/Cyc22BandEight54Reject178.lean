module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project178

private def p : Plan where
  transform := Matrix.of
    ![![55791,66950,86008,56125,97719,29956,34749,34749],
      ![18656,55543,512,14523,83255,38893,88884,25352],
      ![89581,90109,28249,88757,74666,39203,81929,45470],
      ![85950,87371,85213,40577,44333,41935,94411,94411],
      ![73657,65040,44444,73180,56169,96433,81544,81544],
      ![28185,52254,86511,5033,92250,30190,90973,54514],
      ![34391,93087,69311,40846,64291,90845,10927,47386],
      ![13754,89592,99707,80923,87263,32509,16538,16538]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![4669,66910,97589,96511,79092],
       ![27439,34052,97611,35443,44820],
       ![33830,43095,46341,16136,37862],
       ![97266,99700,88346,26668,93234],
       ![45038,54272,33516,52881,27657],
       ![91730,1943,36560,72333,17307]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 122 else
    if x = 47 then 123 else
    if x = 60 then 124 else
    if x = 67 then 125 else
    if x = 102 then 126 else
    if x = 115 then 127 else
    if x = 122 then 128 else
    if x = 149 then 129 else
    if x = 156 then 130 else
    if x = 175 then 131 else 0

private theorem full (x : Fin 11) : p.longOK 89 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 89 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 89 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 89 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 89 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 89 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 89 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 89 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 89 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 89 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 89 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 89 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 89 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 89 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 89 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 89 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 89 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 89 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 89 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 89 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 89 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 89 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 89 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 89 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 89 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 89 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 89 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 89 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 89 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 89 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 89 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 89 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 89 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 89 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 89 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 89 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 89 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 89 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 89 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 89 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 89 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 89 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 89 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 89 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 89)).det = 0) :
    Has 89 0 r := by
  refine p.certifies 89 0 full tail ?_ r zero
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

end Project178

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
