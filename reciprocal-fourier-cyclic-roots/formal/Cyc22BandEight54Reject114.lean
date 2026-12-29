module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project114

private def p : Plan where
  transform := Matrix.of
    ![![94333,24171,84402,28514,95281,11697,67899,5302],
      ![60496,88236,21382,58702,28379,21590,26157,22108],
      ![88396,83280,94300,61895,16170,98325,34327,86318],
      ![6753,4295,99889,50871,60152,18375,71599,86254],
      ![61553,41836,19907,9514,33800,92719,64490,71289],
      ![1147,82739,90739,70889,16531,96651,6527,83722],
      ![32398,17783,25090,7522,24457,47718,18141,80547],
      ![54889,57624,64246,12066,25203,12889,10833,64415]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![14817,32648,66655,19437,8139],
       ![73828,92362,26452,10205,53039],
       ![26843,98464,135,89787,54134],
       ![41506,20654,9380,65295,91850],
       ![67344,86950,11668,15259,1],
       ![75634,68885,85691,99989,92809]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 243 else
    if x = 64 then 244 else
    if x = 178 then 245 else 0

private theorem full (x : Fin 11) : p.longOK 57 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 57 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 57 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 57 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 57 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 57 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 57 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 57 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 57 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 57 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 57 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 57 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 57 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 57 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 57 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 57 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 57 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 57 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 57 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 57 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 57 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 57 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 57 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 57 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 57 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 57 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 57 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 57 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 57 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 57 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 57 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 57 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 57 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 57 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 57 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 57 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 57 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 57 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 57 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 57 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 57 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 57 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 57 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 57 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 57)).det = 0) :
    Has 57 0 r := by
  refine p.certifies 57 0 full tail ?_ r zero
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

end Project114

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
