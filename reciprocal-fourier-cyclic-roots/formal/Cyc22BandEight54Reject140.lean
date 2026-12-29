module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project140

private def p : Plan where
  transform := Matrix.of
    ![![54738,87857,86640,96606,21373,37857,11736,11736],
      ![37797,12937,25733,79504,9640,19757,37767,28539],
      ![80414,5618,28188,73445,26396,28606,80109,89337],
      ![77029,93570,59421,50418,42582,63767,70370,70370],
      ![36419,18784,46768,74646,40149,19400,78214,87442],
      ![62601,26490,16221,64815,91867,77220,92702,92702],
      ![2987,71868,20140,20244,92188,12099,62205,62205],
      ![47980,82840,16862,40277,75769,41267,66852,57624]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![65853,38338,10824,83300,41369],
       ![34729,73910,85544,93621,58031],
       ![26923,15289,26652,23094,4181],
       ![4182,27515,8044,19710,26924],
       ![37748,14414,45583,94694,14446],
       ![30546,30515,23334,85544,55030]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 32 else
    if x = 47 then 33 else
    if x = 60 then 34 else
    if x = 67 then 35 else
    if x = 102 then 36 else
    if x = 115 then 37 else
    if x = 122 then 38 else
    if x = 149 then 39 else
    if x = 156 then 40 else
    if x = 175 then 41 else 0

private theorem full (x : Fin 11) : p.longOK 70 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 70 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 70 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 70 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 70 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 70 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 70 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 70 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 70 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 70 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 70 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 70 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 70 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 70 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 70 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 70 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 70 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 70 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 70 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 70 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 70 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 70 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 70 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 70 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 70 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 70 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 70 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 70 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 70 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 70 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 70 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 70 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 70 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 70 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 70 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 70 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 70 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 70 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 70 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 70 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 70 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 70 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 70 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 70 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 70)).det = 0) :
    Has 70 0 r := by
  refine p.certifies 70 0 full tail ?_ r zero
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

end Project140

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
