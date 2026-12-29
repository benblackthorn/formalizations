module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project065

private def p : Plan where
  transform := Matrix.of
    ![![10431,14302,82921,98824,74798,90749,5551,84985],
      ![40576,16375,52713,12535,99501,6899,28693,86117],
      ![26389,55608,50169,88231,69497,9664,27846,52402],
      ![92583,99639,2277,15423,64547,40151,70801,63526],
      ![12731,31929,14908,82941,92921,42395,34399,58644],
      ![91181,50697,73914,17975,58073,260,84298,7300],
      ![10022,27564,19279,40355,60832,41692,81222,35138],
      ![16061,3859,3792,43680,79777,68163,67154,11852]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![92751,99727,15324,71903,35600],
       ![87580,82311,31705,3556,95918],
       ![50810,62666,28038,79918,3768],
       ![44457,62092,71029,66508,7976],
       ![48659,24058,3704,21078,61419],
       ![15765,20364,14187,69441,17521]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 32 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 32 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 32 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 32 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 32 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 32 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 32 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 32 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 32 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 32 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 32 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 32 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 32 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 32 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 32 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 32 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 32 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 32 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 32 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 32 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 32 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 32 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 32 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 32 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 32 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 32 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 32 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 32 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 32 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 32 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 32 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 32 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 32 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 32 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 32 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 32 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 32 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 32 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 32 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 32 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 32 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 32 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 32 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 32 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 32)).det = 0) :
    Has 32 1 r := by
  refine p.certifies 32 1 full tail ?_ r zero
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

end Project065

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
