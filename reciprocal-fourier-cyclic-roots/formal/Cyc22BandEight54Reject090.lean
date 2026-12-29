module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project090

private def p : Plan where
  transform := Matrix.of
    ![![8997,66390,99539,91883,40357,23698,83510,11184],
      ![65021,33479,49954,91206,28776,19205,24848,73901],
      ![14870,79164,52542,97884,55999,63480,96085,23149],
      ![61099,20949,97938,19000,74850,43604,95530,91748],
      ![13779,63780,2530,34127,99593,93338,59971,34435],
      ![92919,7181,29328,70985,70334,51428,60497,11531],
      ![54517,86354,60563,51652,96057,86886,73618,53189],
      ![88763,42667,7570,43218,33989,18325,5896,836]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![88179,46343,17163,75978,38432],
       ![91151,93278,26174,63714,62802],
       ![45522,338,27265,20080,28201],
       ![53468,3782,44293,89972,50645],
       ![85109,60275,17590,47014,73369],
       ![36534,95956,67496,3214,46523]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 231 else 0

private theorem full (x : Fin 11) : p.longOK 45 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 45 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 45 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 45 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 45 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 45 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 45 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 45 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 45 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 45 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 45 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 45 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 45 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 45 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 45 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 45 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 45 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 45 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 45 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 45 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 45 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 45 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 45 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 45 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 45 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 45 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 45 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 45 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 45 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 45 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 45 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 45 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 45 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 45 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 45 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 45 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 45 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 45 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 45 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 45 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 45 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 45 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 45 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 45 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 45)).det = 0) :
    Has 45 0 r := by
  refine p.certifies 45 0 full tail ?_ r zero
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

end Project090

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
