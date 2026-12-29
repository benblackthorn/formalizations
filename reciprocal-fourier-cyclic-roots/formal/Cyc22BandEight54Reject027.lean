module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project027

private def p : Plan where
  transform := Matrix.of
    ![![21350,11980,15712,66148,87853,43033,5363,48535],
      ![28008,15654,23548,13897,64824,20855,53017,80170],
      ![42112,68675,5903,77602,96222,23728,60768,24954],
      ![52853,33486,25033,73378,29036,3253,91630,91295],
      ![76129,69846,4049,24288,34396,70919,83376,36961],
      ![18703,4168,54217,68350,11707,22720,7955,12162],
      ![68796,42624,16334,59868,77451,21220,39617,74054],
      ![92014,53540,55186,16433,98466,94245,58238,31833]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![66006,68169,65617,89255,70660],
       ![94573,9146,57169,62682,44507],
       ![59628,68375,10553,32993,18314],
       ![67571,93466,69999,37001,12711],
       ![76877,11658,52775,52943,25235],
       ![70176,80947,16709,52789,95018]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 13 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 13 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 13 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 13 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 13 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 13 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 13 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 13 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 13 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 13 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 13 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 13 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 13 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 13 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 13 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 13 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 13 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 13 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 13 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 13 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 13 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 13 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 13 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 13 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 13 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 13 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 13 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 13 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 13 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 13 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 13 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 13 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 13 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 13 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 13 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 13 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 13 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 13 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 13 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 13 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 13 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 13 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 13 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 13 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 13)).det = 0) :
    Has 13 1 r := by
  refine p.certifies 13 1 full tail ?_ r zero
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

end Project027

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
