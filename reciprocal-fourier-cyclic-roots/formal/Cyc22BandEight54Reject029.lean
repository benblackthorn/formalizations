module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project029

private def p : Plan where
  transform := Matrix.of
    ![![16781,45731,63618,72746,23630,77574,52611,47274],
      ![53531,69866,59486,54465,12464,99779,61976,88388],
      ![87326,38966,89982,28453,80565,48648,68048,57967],
      ![42184,80180,94549,10418,63349,13237,49162,46885],
      ![39059,21466,15111,83692,55679,53573,82239,49145],
      ![97511,14578,66492,74692,13926,26676,56915,49174],
      ![73706,13353,72087,27385,9709,3521,43413,56799],
      ![89858,15833,38630,48113,40651,76956,85591,4332]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![32058,41716,22504,96632,98134],
       ![6120,56991,62435,5036,50858],
       ![91054,40638,20058,90821,30371],
       ![46788,34234,994,84073,70274],
       ![10379,17545,68548,57368,59319],
       ![98182,11943,25303,66311,50964]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 14 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 14 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 14 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 14 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 14 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 14 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 14 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 14 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 14 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 14 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 14 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 14 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 14 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 14 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 14 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 14 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 14 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 14 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 14 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 14 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 14 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 14 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 14 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 14 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 14 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 14 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 14 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 14 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 14 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 14 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 14 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 14 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 14 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 14 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 14 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 14 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 14 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 14 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 14 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 14 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 14 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 14 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 14 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 14 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 14)).det = 0) :
    Has 14 1 r := by
  refine p.certifies 14 1 full tail ?_ r zero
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

end Project029

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
