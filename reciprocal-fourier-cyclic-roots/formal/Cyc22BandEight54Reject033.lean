module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project033

private def p : Plan where
  transform := Matrix.of
    ![![2239,75287,83190,63651,28129,79109,38151,30209],
      ![98544,27508,756,31308,99271,73111,21318,48148],
      ![29370,7733,25939,55565,64035,22789,2940,91602],
      ![82946,85701,8790,83944,10929,51448,23235,52971],
      ![60858,70312,26214,31898,444,79962,33312,96964],
      ![77302,82481,32532,98960,9224,25108,60459,13898],
      ![87465,51209,27956,85795,21546,51484,25860,48649],
      ![61232,99724,94596,48834,66395,16953,94698,17523]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![68808,22169,10200,80403,96972],
       ![29826,74440,55891,90228,93798],
       ![58127,66184,46801,29113,67313],
       ![95858,16940,31897,7529,33622],
       ![24167,93476,6554,4078,44578],
       ![47815,54992,63809,88845,73126]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 16 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 16 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 16 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 16 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 16 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 16 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 16 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 16 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 16 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 16 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 16 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 16 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 16 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 16 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 16 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 16 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 16 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 16 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 16 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 16 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 16 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 16 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 16 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 16 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 16 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 16 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 16 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 16 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 16 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 16 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 16 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 16 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 16 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 16 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 16 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 16 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 16 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 16 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 16 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 16 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 16 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 16 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 16 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 16 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 16)).det = 0) :
    Has 16 1 r := by
  refine p.certifies 16 1 full tail ?_ r zero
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

end Project033

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
