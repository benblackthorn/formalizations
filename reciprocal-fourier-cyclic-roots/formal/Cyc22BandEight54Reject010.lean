module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project010

private def p : Plan where
  transform := Matrix.of
    ![![50113,59649,23172,13690,3363,21910,89768,38309],
      ![95292,74427,45501,59723,25030,37380,78552,84050],
      ![5143,77225,30907,66643,20064,62435,70214,67333],
      ![99430,88672,411,59926,51534,28262,61439,10290],
      ![33175,19889,21491,88263,87160,7262,40,42693],
      ![66532,38296,82059,78424,34662,96317,30767,72898],
      ![7056,74274,738,61819,56095,29030,12027,58934],
      ![43224,67523,95694,71467,22065,17377,57157,25457]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![41011,66434,15800,86677,90052],
       ![12960,26627,67182,15403,77811],
       ![98990,90688,98242,2,12052],
       ![58691,51530,50300,91707,47746],
       ![98889,25938,28532,96779,49836],
       ![5680,13754,31254,30986,18318]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 191 else 0

private theorem full (x : Fin 11) : p.longOK 5 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 5 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 5 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 5 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 5 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 5 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 5 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 5 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 5 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 5 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 5 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 5 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 5 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 5 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 5 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 5 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 5 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 5 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 5 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 5 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 5 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 5 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 5 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 5 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 5 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 5 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 5 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 5 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 5 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 5 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 5 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 5 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 5 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 5 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 5 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 5 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 5 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 5 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 5 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 5 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 5 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 5 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 5 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 5 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 5)).det = 0) :
    Has 5 0 r := by
  refine p.certifies 5 0 full tail ?_ r zero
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

end Project010

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
