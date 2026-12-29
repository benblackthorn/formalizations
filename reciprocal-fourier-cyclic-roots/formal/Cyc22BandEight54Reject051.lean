module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project051

private def p : Plan where
  transform := Matrix.of
    ![![18631,21471,29493,80997,29869,67086,9953,42474],
      ![34367,11619,9690,64589,10212,13407,32613,23485],
      ![8286,63870,83236,77262,78832,34012,93416,61041],
      ![23102,45160,28616,38840,58487,17457,45222,43089],
      ![86786,35724,81969,28182,53926,75626,35167,2584],
      ![71650,32167,11391,35344,85787,90278,77599,95739],
      ![43794,45509,70324,64204,9224,81888,36415,48606],
      ![13358,44453,85245,10546,73627,20210,69579,82946]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![84586,33890,28711,37331,46450],
       ![17438,92607,16496,57897,40112],
       ![84139,35581,40728,71251,37039],
       ![34470,28417,51114,10314,27106],
       ![84683,35656,63538,64211,58045],
       ![99606,10029,23844,50016,19815]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 25 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 25 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 25 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 25 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 25 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 25 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 25 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 25 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 25 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 25 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 25 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 25 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 25 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 25 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 25 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 25 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 25 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 25 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 25 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 25 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 25 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 25 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 25 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 25 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 25 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 25 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 25 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 25 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 25 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 25 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 25 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 25 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 25 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 25 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 25 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 25 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 25 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 25 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 25 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 25 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 25 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 25 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 25 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 25 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 25)).det = 0) :
    Has 25 1 r := by
  refine p.certifies 25 1 full tail ?_ r zero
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

end Project051

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
