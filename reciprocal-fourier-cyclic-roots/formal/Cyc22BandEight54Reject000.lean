module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project000

private def p : Plan where
  transform := Matrix.of
    ![![25116,7622,55868,13179,48202,93219,79342,77417],
      ![36020,9847,34562,66556,52997,646,48403,50942],
      ![37241,70479,61162,80463,50628,93988,83543,22451],
      ![51610,12043,48390,39784,48155,62125,88685,49172],
      ![46462,90561,63635,10471,38849,92347,62535,95095],
      ![19110,35842,2375,81337,61318,20035,85400,94547],
      ![65689,7591,24219,89855,12628,61872,78031,60079],
      ![18726,65988,9762,18319,87187,75723,74007,50252]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![35430,32212,66939,233,65169],
       ![48905,2044,7498,41670,99866],
       ![88001,43591,91032,16258,61092],
       ![20376,62043,14672,10052,92840],
       ![30102,97802,3525,17598,50956],
       ![64588,42392,30965,74347,87682]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 184 else 0

private theorem full (x : Fin 11) : p.longOK 0 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 0 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 0 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 0 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 0 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 0 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 0 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 0 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 0 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 0 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 0 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 0 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 0 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 0 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 0 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 0 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 0 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 0 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 0 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 0 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 0 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 0 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 0 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 0 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 0 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 0 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 0 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 0 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 0 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 0 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 0 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 0 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 0 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 0 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 0 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 0 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 0 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 0 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 0 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 0 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 0 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 0 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 0 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 0 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 0)).det = 0) :
    Has 0 0 r := by
  refine p.certifies 0 0 full tail ?_ r zero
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

end Project000

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
