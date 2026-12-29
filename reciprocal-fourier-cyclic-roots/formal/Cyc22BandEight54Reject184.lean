module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project184

private def p : Plan where
  transform := Matrix.of
    ![![22035,74074,19967,60182,89490,39761,3805,64513],
      ![96895,17479,35938,12069,13285,99668,48122,13029],
      ![62419,62942,87024,67072,7716,30177,86726,52855],
      ![68629,45487,57053,60659,89491,80372,61329,69585],
      ![58298,8146,97723,49918,65676,72664,90460,94016],
      ![71525,60458,83216,91865,57691,51907,68926,73566],
      ![5266,15491,21197,46132,6660,50872,41696,90286],
      ![14898,15896,97837,12067,69955,74534,98891,42105]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![68852,12349,26891,57953,68380],
       ![75002,51180,80131,21585,59897],
       ![80718,55885,61882,86825,35288],
       ![54156,69576,47024,91059,35633],
       ![64593,33150,953,91551,45716],
       ![56642,77832,83091,50990,55058]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 284 else 0

private theorem full (x : Fin 11) : p.longOK 92 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 92 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 92 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 92 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 92 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 92 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 92 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 92 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 92 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 92 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 92 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 92 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 92 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 92 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 92 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 92 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 92 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 92 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 92 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 92 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 92 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 92 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 92 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 92 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 92 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 92 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 92 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 92 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 92 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 92 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 92 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 92 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 92 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 92 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 92 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 92 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 92 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 92 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 92 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 92 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 92 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 92 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 92 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 92 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 92)).det = 0) :
    Has 92 0 r := by
  refine p.certifies 92 0 full tail ?_ r zero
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

end Project184

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
