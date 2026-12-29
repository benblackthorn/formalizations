module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project083

private def p : Plan where
  transform := Matrix.of
    ![![69255,5817,30547,43182,33204,47535,60401,11750],
      ![42457,14119,54435,60674,28636,55289,4849,43421],
      ![87180,33056,80055,91281,8213,5002,55613,68168],
      ![69489,60149,95426,15949,51390,41092,86346,64935],
      ![83782,58699,73543,1312,85254,28140,36149,51779],
      ![8315,86159,58387,29739,94080,23300,51515,55651],
      ![39245,83517,46037,53257,43838,5233,8819,11237],
      ![242,58448,61525,4579,55349,94382,96272,93023]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![38654,65263,97761,53258,26724],
       ![63057,11591,71613,25356,7381],
       ![33228,63862,93177,50451,52284],
       ![81661,81565,38412,13188,70939],
       ![84234,87347,53484,89583,9172],
       ![99129,90335,45516,68136,33481]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 41 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 41 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 41 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 41 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 41 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 41 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 41 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 41 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 41 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 41 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 41 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 41 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 41 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 41 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 41 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 41 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 41 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 41 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 41 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 41 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 41 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 41 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 41 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 41 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 41 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 41 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 41 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 41 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 41 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 41 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 41 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 41 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 41 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 41 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 41 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 41 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 41 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 41 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 41 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 41 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 41 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 41 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 41 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 41 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 41)).det = 0) :
    Has 41 1 r := by
  refine p.certifies 41 1 full tail ?_ r zero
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

end Project083

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
