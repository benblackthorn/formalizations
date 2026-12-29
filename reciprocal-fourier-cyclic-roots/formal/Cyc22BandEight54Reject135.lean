module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project135

private def p : Plan where
  transform := Matrix.of
    ![![47017,91102,96216,83698,91779,2708,8868,47969],
      ![31920,69783,75081,45702,22598,85520,24081,48349],
      ![57942,59516,38196,86894,2544,89250,72613,26524],
      ![47081,61337,74053,38208,46756,64154,56092,51059],
      ![81321,13372,37175,10664,6181,10187,43373,92512],
      ![92000,87563,67817,73387,87376,17384,65666,62611],
      ![47593,57993,38207,66276,68239,23756,42846,13800],
      ![95082,59289,73210,95126,74491,7014,86425,57140]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![52163,57961,68816,92151,66576],
       ![31174,68219,63265,53805,83407],
       ![31810,25832,48284,86103,20072],
       ![21786,84982,47272,24711,33524],
       ![57993,25973,57852,40387,5760],
       ![5055,37005,14483,2815,90633]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 149 then 254 else
    if x = 269 then 255 else 0

private theorem full (x : Fin 11) : p.longOK 67 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 67 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 67 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 67 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 67 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 67 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 67 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 67 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 67 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 67 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 67 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 67 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 67 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 67 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 67 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 67 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 67 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 67 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 67 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 67 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 67 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 67 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 67 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 67 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 67 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 67 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 67 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 67 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 67 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 67 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 67 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 67 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 67 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 67 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 67 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 67 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 67 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 67 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 67 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 67 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 67 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 67 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 67 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 67 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 67)).det = 0) :
    Has 67 1 r := by
  refine p.certifies 67 1 full tail ?_ r zero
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

end Project135

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
