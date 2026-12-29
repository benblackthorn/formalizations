module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project120

private def p : Plan where
  transform := Matrix.of
    ![![77390,8550,41669,47582,42563,43674,6854,67235],
      ![65146,88739,71043,38116,52439,7633,46246,61622],
      ![22590,83622,41183,53290,76382,6668,5701,64716],
      ![84852,19071,46087,60994,28598,92012,41190,6409],
      ![41467,88892,9431,4629,32110,14839,60630,1068],
      ![39805,58098,18849,42808,19572,58343,39414,81375],
      ![33619,55221,18219,42233,67709,26597,93901,96503],
      ![35096,97762,53492,10321,80591,50207,6037,21036]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![28974,32729,74567,5811,44081],
       ![69528,77537,77342,15293,32075],
       ![69095,91928,79495,71012,64436],
       ![94779,48525,26485,10781,72130],
       ![61852,75379,11161,3446,599],
       ![31917,51767,34672,44566,39897]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 248 else 0

private theorem full (x : Fin 11) : p.longOK 60 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 60 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 60 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 60 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 60 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 60 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 60 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 60 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 60 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 60 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 60 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 60 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 60 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 60 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 60 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 60 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 60 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 60 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 60 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 60 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 60 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 60 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 60 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 60 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 60 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 60 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 60 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 60 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 60 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 60 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 60 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 60 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 60 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 60 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 60 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 60 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 60 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 60 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 60 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 60 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 60 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 60 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 60 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 60 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 60)).det = 0) :
    Has 60 0 r := by
  refine p.certifies 60 0 full tail ?_ r zero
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

end Project120

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
