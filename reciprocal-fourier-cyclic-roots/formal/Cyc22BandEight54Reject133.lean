module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project133

private def p : Plan where
  transform := Matrix.of
    ![![72356,78956,36082,1502,47438,11046,37720,56257],
      ![97467,86451,51581,84277,80108,49316,6340,53874],
      ![14169,94574,7069,32962,21834,91764,70219,73645],
      ![50505,45339,50043,23274,5482,51983,91159,2672],
      ![52416,83330,42823,53474,84864,47959,91738,19422],
      ![45835,74942,9302,74218,69043,20098,49469,431],
      ![97833,74762,96205,88178,52828,47428,42350,73774],
      ![69375,61592,6868,42079,38367,80370,10969,19898]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![25003,38280,39525,12850,7898],
       ![51368,47109,41618,82431,36689],
       ![99484,64499,62466,93938,10267],
       ![37362,89999,49860,24441,97749],
       ![38791,37972,93296,70485,24113],
       ![47964,22113,13207,15827,23265]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 66 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 66 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 66 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 66 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 66 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 66 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 66 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 66 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 66 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 66 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 66 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 66 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 66 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 66 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 66 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 66 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 66 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 66 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 66 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 66 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 66 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 66 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 66 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 66 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 66 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 66 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 66 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 66 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 66 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 66 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 66 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 66 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 66 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 66 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 66 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 66 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 66 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 66 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 66 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 66 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 66 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 66 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 66 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 66 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 66)).det = 0) :
    Has 66 1 r := by
  refine p.certifies 66 1 full tail ?_ r zero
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

end Project133

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
