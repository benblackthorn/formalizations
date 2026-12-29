module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project053

private def p : Plan where
  transform := Matrix.of
    ![![89910,59477,80380,29199,46521,34886,14855,44737],
      ![80588,16950,32091,69525,48793,41729,20353,89935],
      ![5359,89714,88399,81989,78017,48770,88070,19637],
      ![72173,94423,39894,4102,77106,17972,12502,81792],
      ![98470,24991,46501,27067,13650,62241,55742,71302],
      ![20687,81492,73984,41220,82058,61296,23714,15513],
      ![94069,6054,523,51207,65313,13211,97472,72115],
      ![38700,26863,38192,95655,88497,19868,87256,4933]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![54081,65326,51614,27961,66479],
       ![17537,19513,98412,68663,82448],
       ![67489,40533,86204,3076,28963],
       ![53400,40368,36159,77849,17876],
       ![84839,11760,57704,71918,59790],
       ![11726,76782,54131,71721,56192]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 26 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 26 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 26 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 26 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 26 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 26 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 26 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 26 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 26 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 26 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 26 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 26 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 26 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 26 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 26 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 26 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 26 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 26 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 26 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 26 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 26 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 26 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 26 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 26 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 26 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 26 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 26 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 26 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 26 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 26 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 26 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 26 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 26 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 26 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 26 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 26 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 26 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 26 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 26 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 26 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 26 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 26 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 26 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 26 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 26)).det = 0) :
    Has 26 1 r := by
  refine p.certifies 26 1 full tail ?_ r zero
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

end Project053

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
