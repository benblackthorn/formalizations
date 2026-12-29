module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project148

private def p : Plan where
  transform := Matrix.of
    ![![57868,68626,14698,11452,31111,67930,63769,89075],
      ![77357,81140,73789,59628,90095,37320,60963,50172],
      ![25219,23963,2584,93321,55391,19389,63542,9572],
      ![89534,26253,8920,35581,23385,25348,11708,51163],
      ![92650,43522,80039,36434,50890,69340,73028,9615],
      ![87512,22855,15641,65948,6637,26396,75811,96841],
      ![46590,67394,48224,25522,38693,14227,36791,32731],
      ![23226,66211,56078,72078,3771,40023,14352,60795]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![73139,55164,19278,48603,34874],
       ![93910,46414,85469,53628,71671],
       ![23259,82662,52091,68853,2277],
       ![94278,18343,82883,20282,5690],
       ![91953,79994,60035,23062,14446],
       ![23424,17395,216,85544,71023]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 62 else
    if x = 47 then 63 else
    if x = 60 then 64 else
    if x = 67 then 65 else
    if x = 102 then 66 else
    if x = 115 then 67 else
    if x = 122 then 68 else
    if x = 149 then 69 else
    if x = 156 then 70 else
    if x = 175 then 71 else 0

private theorem full (x : Fin 11) : p.longOK 74 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 74 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 74 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 74 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 74 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 74 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 74 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 74 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 74 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 74 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 74 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 74 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 74 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 74 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 74 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 74 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 74 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 74 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 74 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 74 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 74 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 74 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 74 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 74 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 74 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 74 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 74 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 74 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 74 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 74 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 74 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 74 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 74 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 74 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 74 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 74 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 74 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 74 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 74 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 74 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 74 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 74 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 74 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 74 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 74)).det = 0) :
    Has 74 0 r := by
  refine p.certifies 74 0 full tail ?_ r zero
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

end Project148

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
