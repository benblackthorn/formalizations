module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project048

private def p : Plan where
  transform := Matrix.of
    ![![38091,84222,99274,4059,88375,46998,99961,38976],
      ![84929,34481,7812,96300,86600,53341,12561,23940],
      ![61177,57814,1930,51711,99265,61906,96434,69718],
      ![65781,23465,90966,47912,25733,87733,91017,67348],
      ![1145,5983,63388,17605,26471,2866,36530,45994],
      ![88419,29000,8155,21127,67207,41929,48453,95674],
      ![6842,84196,7844,18673,49459,10589,45706,76664],
      ![53581,80803,20604,42586,56845,94602,69293,81641]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![16686,31040,9034,5643,59677],
       ![76168,33576,75850,23340,5529],
       ![95384,81205,36647,67499,26877],
       ![4303,10058,94486,14279,89332],
       ![19837,57127,14437,16963,50155],
       ![6640,13498,61631,16915,40617]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 210 else 0

private theorem full (x : Fin 11) : p.longOK 24 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 24 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 24 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 24 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 24 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 24 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 24 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 24 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 24 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 24 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 24 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 24 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 24 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 24 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 24 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 24 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 24 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 24 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 24 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 24 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 24 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 24 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 24 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 24 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 24 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 24 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 24 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 24 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 24 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 24 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 24 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 24 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 24 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 24 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 24 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 24 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 24 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 24 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 24 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 24 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 24 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 24 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 24 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 24 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 24)).det = 0) :
    Has 24 0 r := by
  refine p.certifies 24 0 full tail ?_ r zero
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

end Project048

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
