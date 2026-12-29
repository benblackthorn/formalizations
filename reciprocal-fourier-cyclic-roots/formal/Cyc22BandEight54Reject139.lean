module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project139

private def p : Plan where
  transform := Matrix.of
    ![![9769,82678,48253,24942,59193,75214,72309,25281],
      ![35102,36676,63538,62451,60135,41193,11638,409],
      ![31041,70587,85416,31263,8398,53116,88108,23776],
      ![83923,38395,96924,26253,37632,51531,62339,12489],
      ![5958,82602,29948,42274,99033,56698,46163,33357],
      ![95765,91198,67640,85944,57786,5023,98423,82306],
      ![89900,98873,66461,82359,41271,33583,24192,8149],
      ![48507,98937,41775,44478,36516,83606,96783,14215]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![5216,83758,80289,68655,56125],
       ![29747,24557,38504,4284,56048],
       ![69405,20430,12370,72224,29493],
       ![4830,88401,86578,41249,49788],
       ![83705,16980,1696,46966,28566],
       ![7078,65846,80535,66594,79952]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 69 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 69 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 69 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 69 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 69 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 69 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 69 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 69 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 69 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 69 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 69 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 69 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 69 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 69 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 69 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 69 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 69 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 69 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 69 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 69 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 69 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 69 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 69 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 69 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 69 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 69 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 69 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 69 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 69 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 69 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 69 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 69 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 69 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 69 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 69 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 69 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 69 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 69 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 69 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 69 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 69 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 69 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 69 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 69 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 69)).det = 0) :
    Has 69 1 r := by
  refine p.certifies 69 1 full tail ?_ r zero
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

end Project139

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
