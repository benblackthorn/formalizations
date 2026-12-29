module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project182

private def p : Plan where
  transform := Matrix.of
    ![![72432,66203,51254,86497,83885,57230,17616,27995],
      ![81999,66900,54961,21367,65438,58540,23465,71087],
      ![76949,41541,73791,41543,10772,95377,48867,77854],
      ![18598,25338,19976,50575,39887,38831,10043,23046],
      ![19606,36572,64191,62376,62609,67994,88986,10742],
      ![28998,45922,25305,12064,38855,85076,41747,62924],
      ![76489,76744,4836,12385,68025,34580,72548,37735],
      ![24894,40744,5659,13166,30493,62327,96692,88581]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![52434,1133,91803,29088,56361],
       ![59093,99344,87279,12870,28370],
       ![81508,80683,29161,32923,86548],
       ![30249,72855,14800,90372,82570],
       ![68499,63266,40369,95781,61052],
       ![8189,82682,36560,38938,85062]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 142 else
    if x = 47 then 143 else
    if x = 60 then 144 else
    if x = 67 then 145 else
    if x = 102 then 146 else
    if x = 115 then 147 else
    if x = 122 then 148 else
    if x = 149 then 149 else
    if x = 156 then 150 else
    if x = 175 then 151 else 0

private theorem full (x : Fin 11) : p.longOK 91 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 91 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 91 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 91 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 91 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 91 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 91 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 91 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 91 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 91 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 91 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 91 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 91 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 91 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 91 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 91 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 91 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 91 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 91 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 91 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 91 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 91 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 91 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 91 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 91 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 91 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 91 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 91 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 91 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 91 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 91 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 91 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 91 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 91 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 91 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 91 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 91 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 91 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 91 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 91 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 91 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 91 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 91 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 91 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 91)).det = 0) :
    Has 91 0 r := by
  refine p.certifies 91 0 full tail ?_ r zero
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

end Project182

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
