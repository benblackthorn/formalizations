module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project124

private def p : Plan where
  transform := Matrix.of
    ![![35615,90729,84052,22412,60375,42197,18880,32124],
      ![57109,32568,66846,63137,64666,21148,43842,19354],
      ![98976,82926,6928,98679,31591,69407,45345,4366],
      ![58278,93750,42156,15754,43350,17235,91915,44147],
      ![77220,73512,62919,58829,27966,4197,26133,70133],
      ![37829,54054,28817,57209,69018,51914,4960,90062],
      ![3913,95500,36769,88462,71969,99102,78264,19256],
      ![31025,76907,71477,95473,31029,94764,90625,20531]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![95959,43754,14388,7881,47745],
       ![83810,78377,84170,96359,16329],
       ![43871,69385,29273,58785,1336],
       ![28898,72797,25238,75721,77041],
       ![99766,83227,16338,37356,55513],
       ![97151,61127,22746,71043,9670]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 250 else 0

private theorem full (x : Fin 11) : p.longOK 62 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 62 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 62 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 62 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 62 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 62 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 62 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 62 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 62 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 62 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 62 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 62 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 62 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 62 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 62 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 62 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 62 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 62 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 62 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 62 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 62 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 62 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 62 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 62 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 62 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 62 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 62 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 62 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 62 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 62 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 62 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 62 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 62 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 62 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 62 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 62 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 62 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 62 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 62 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 62 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 62 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 62 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 62 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 62 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 62)).det = 0) :
    Has 62 0 r := by
  refine p.certifies 62 0 full tail ?_ r zero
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

end Project124

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
