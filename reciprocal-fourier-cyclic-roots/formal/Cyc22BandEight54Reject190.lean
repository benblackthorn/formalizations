module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project190

private def p : Plan where
  transform := Matrix.of
    ![![82311,16018,46497,18166,1104,92798,54174,17010],
      ![99379,52975,63660,9793,32055,75196,7201,70334],
      ![65789,64699,85991,53118,32490,87376,48313,64780],
      ![2499,66290,3834,18914,34342,94599,90294,47858],
      ![50845,27485,33576,53468,36007,51874,10878,54098],
      ![41089,64880,70113,62933,23066,36444,28607,5603],
      ![23458,29743,84762,3326,74968,99873,18601,72274],
      ![34595,77874,11531,80255,65941,61786,41905,68007]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![86358,30936,53542,18903,78113],
       ![77341,73109,73995,90320,84118],
       ![66990,6981,64305,40217,21935],
       ![6452,42567,89251,96935,53574],
       ![16381,53570,88292,21903,68296],
       ![46450,92809,30578,31694,93927]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 174 else
    if x = 47 then 175 else
    if x = 60 then 176 else
    if x = 67 then 177 else
    if x = 102 then 178 else
    if x = 115 then 179 else
    if x = 122 then 180 else
    if x = 149 then 181 else
    if x = 156 then 182 else
    if x = 175 then 183 else 0

private theorem full (x : Fin 11) : p.longOK 95 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 95 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 95 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 95 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 95 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 95 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 95 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 95 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 95 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 95 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 95 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 95 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 95 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 95 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 95 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 95 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 95 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 95 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 95 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 95 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 95 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 95 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 95 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 95 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 95 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 95 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 95 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 95 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 95 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 95 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 95 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 95 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 95 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 95 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 95 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 95 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 95 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 95 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 95 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 95 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 95 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 95 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 95 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 95 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 95)).det = 0) :
    Has 95 0 r := by
  refine p.certifies 95 0 full tail ?_ r zero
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

end Project190

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
