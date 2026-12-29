module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project003

private def p : Plan where
  transform := Matrix.of
    ![![99555,34957,50908,42994,21564,57735,31612,60640],
      ![10036,50329,23713,66706,49198,87603,15706,96673],
      ![43373,68288,79089,63274,45949,57884,94274,47824],
      ![20188,42809,38272,94457,4256,11532,53835,34624],
      ![49936,40049,3324,20244,36434,30654,75450,43882],
      ![7184,14607,70693,14864,92634,48701,97446,53835],
      ![49831,21638,91507,3684,33322,46121,61445,92416],
      ![19871,27296,42458,93741,16616,59734,70187,70061]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![51033,57277,86896,70368,34400],
       ![83285,37419,34330,26334,18615],
       ![14985,15013,62765,51384,55836],
       ![96467,15791,75168,83758,28790],
       ![18184,40520,91777,35328,14174],
       ![80563,59099,45633,28481,86198]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 1 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 1 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 1 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 1 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 1 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 1 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 1 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 1 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 1 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 1 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 1 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 1 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 1 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 1 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 1 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 1 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 1 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 1 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 1 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 1 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 1 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 1 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 1 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 1 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 1 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 1 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 1 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 1 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 1 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 1 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 1 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 1 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 1 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 1 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 1 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 1 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 1 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 1 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 1 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 1 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 1 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 1 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 1 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 1 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 1)).det = 0) :
    Has 1 1 r := by
  refine p.certifies 1 1 full tail ?_ r zero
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

end Project003

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
