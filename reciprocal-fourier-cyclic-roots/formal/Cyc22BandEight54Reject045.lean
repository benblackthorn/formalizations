module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project045

private def p : Plan where
  transform := Matrix.of
    ![![37346,88340,57009,82746,91523,38367,85258,19367],
      ![10167,36602,57411,98069,71092,66506,54703,5414],
      ![53335,35553,67746,46269,20264,12318,28187,36301],
      ![25675,42533,91500,56692,68270,99048,85339,30898],
      ![35387,23409,4751,91627,6956,58813,65365,13665],
      ![2493,69169,66288,42023,8115,73540,11072,27273],
      ![92688,47281,55998,42886,13391,65162,50786,31772],
      ![42883,57077,99252,39643,20362,86201,19254,35292]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![49619,39472,23629,94384,74435],
       ![37774,13778,12679,99357,9147],
       ![76086,81394,64223,78575,9111],
       ![85790,28846,33198,41958,60112],
       ![83467,5009,68408,87836,38560],
       ![78069,3312,24997,8140,15459]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 22 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 22 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 22 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 22 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 22 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 22 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 22 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 22 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 22 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 22 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 22 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 22 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 22 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 22 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 22 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 22 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 22 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 22 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 22 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 22 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 22 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 22 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 22 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 22 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 22 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 22 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 22 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 22 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 22 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 22 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 22 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 22 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 22 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 22 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 22 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 22 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 22 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 22 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 22 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 22 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 22 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 22 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 22 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 22 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 22)).det = 0) :
    Has 22 1 r := by
  refine p.certifies 22 1 full tail ?_ r zero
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

end Project045

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
