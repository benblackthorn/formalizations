module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project137

private def p : Plan where
  transform := Matrix.of
    ![![42817,50331,65667,54282,34172,33109,6388,20088],
      ![49888,99017,49748,78831,50290,28928,73621,91666],
      ![12200,88566,34364,47021,83731,8425,14031,56589],
      ![17825,27088,23477,33206,64327,26194,43359,54811],
      ![92834,95706,46057,51253,40756,6522,40726,50071],
      ![36617,15386,6084,35245,2740,61649,71826,55437],
      ![92548,19804,79967,21243,11617,56454,97930,31599],
      ![55236,4066,94600,78883,12340,78692,52083,39703]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![34297,995,8012,88105,46936],
       ![8625,5177,93836,70065,89753],
       ![15513,68532,33701,5398,76873],
       ![62793,73409,49205,3415,9599],
       ![82099,65406,53596,52812,66506],
       ![96645,86453,61622,80177,10305]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 68 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 68 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 68 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 68 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 68 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 68 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 68 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 68 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 68 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 68 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 68 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 68 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 68 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 68 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 68 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 68 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 68 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 68 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 68 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 68 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 68 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 68 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 68 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 68 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 68 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 68 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 68 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 68 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 68 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 68 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 68 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 68 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 68 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 68 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 68 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 68 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 68 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 68 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 68 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 68 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 68 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 68 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 68 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 68 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 68)).det = 0) :
    Has 68 1 r := by
  refine p.certifies 68 1 full tail ?_ r zero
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

end Project137

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
