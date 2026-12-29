module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project152

private def p : Plan where
  transform := Matrix.of
    ![![36418,74293,63864,67695,31694,41944,47177,8900],
      ![4231,79581,46844,57998,90628,19710,89707,67550],
      ![48469,35628,41741,94951,25960,48244,59981,74283],
      ![60869,10480,47533,79329,51700,40089,3117,49249],
      ![39921,75657,34978,2005,31394,39828,4256,72338],
      ![80477,78096,43645,99335,36631,25004,86458,52894],
      ![88936,37929,34236,66914,65025,20747,20861,17212],
      ![40644,8300,87123,31728,66932,64407,88407,57538]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![93164,80327,86879,80584,45888],
       ![42875,31585,74364,73034,76625],
       ![67455,36053,9379,11700,16184],
       ![23043,79100,32886,26620,15161],
       ![69360,81523,65801,22490,14446],
       ![4075,91375,30663,85544,31677]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 82 else
    if x = 47 then 83 else
    if x = 60 then 84 else
    if x = 67 then 85 else
    if x = 102 then 86 else
    if x = 115 then 87 else
    if x = 122 then 88 else
    if x = 149 then 89 else
    if x = 156 then 90 else
    if x = 175 then 91 else 0

private theorem full (x : Fin 11) : p.longOK 76 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 76 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 76 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 76 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 76 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 76 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 76 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 76 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 76 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 76 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 76 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 76 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 76 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 76 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 76 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 76 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 76 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 76 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 76 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 76 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 76 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 76 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 76 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 76 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 76 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 76 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 76 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 76 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 76 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 76 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 76 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 76 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 76 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 76 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 76 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 76 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 76 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 76 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 76 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 76 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 76 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 76 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 76 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 76 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 76)).det = 0) :
    Has 76 0 r := by
  refine p.certifies 76 0 full tail ?_ r zero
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

end Project152

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
