module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project050

private def p : Plan where
  transform := Matrix.of
    ![![64585,87727,45381,42746,75744,78380,62116,43277],
      ![40989,87422,77253,63741,22684,82632,16368,8875],
      ![51754,79135,68817,71668,6925,97220,18880,5565],
      ![92650,45689,8531,21827,94629,91737,2627,42274],
      ![6587,72681,97087,2010,30459,84655,9063,97422],
      ![76123,39284,32066,73927,23045,16259,16545,22724],
      ![41686,45024,45823,63353,29945,11733,64375,98025],
      ![25591,42993,25006,60692,16542,37339,10008,81802]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![50489,62447,72199,95873,92720],
       ![43840,65276,42545,20858,1533],
       ![76473,37386,86674,25965,45342],
       ![21253,60038,309,94634,51235],
       ![85029,83612,84495,43130,50197],
       ![33386,56291,12986,89754,92201]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 211 else 0

private theorem full (x : Fin 11) : p.longOK 25 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 25 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 25 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 25 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 25 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 25 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 25 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 25 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 25 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 25 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 25 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 25 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 25 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 25 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 25 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 25 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 25 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 25 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 25 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 25 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 25 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 25 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 25 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 25 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 25 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 25 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 25 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 25 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 25 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 25 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 25 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 25 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 25 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 25 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 25 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 25 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 25 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 25 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 25 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 25 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 25 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 25 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 25 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 25 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 25)).det = 0) :
    Has 25 0 r := by
  refine p.certifies 25 0 full tail ?_ r zero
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

end Project050

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
