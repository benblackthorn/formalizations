module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project096

private def p : Plan where
  transform := Matrix.of
    ![![24774,55041,92337,33668,52648,88984,32762,64552],
      ![87588,67204,12939,65337,28271,9891,27470,45408],
      ![14021,92156,69009,94902,98343,15822,57468,30108],
      ![23604,85572,25697,6075,20720,35290,82282,59914],
      ![35433,53938,55078,81483,98391,57490,25538,39509],
      ![74054,27344,20673,77390,7980,99114,69849,79254],
      ![45337,3386,88147,69477,82632,99044,64963,84418],
      ![95154,15323,36084,71623,10979,94320,39632,96792]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![66990,89046,39650,67274,84963],
       ![14848,72160,80765,18974,14568],
       ![49992,65650,40148,57138,58108],
       ![56498,91128,43434,20351,50726],
       ![40519,36013,10940,46526,22498],
       ![71125,45966,85035,89709,69109]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 234 else 0

private theorem full (x : Fin 11) : p.longOK 48 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 48 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 48 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 48 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 48 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 48 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 48 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 48 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 48 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 48 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 48 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 48 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 48 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 48 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 48 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 48 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 48 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 48 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 48 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 48 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 48 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 48 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 48 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 48 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 48 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 48 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 48 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 48 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 48 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 48 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 48 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 48 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 48 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 48 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 48 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 48 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 48 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 48 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 48 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 48 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 48 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 48 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 48 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 48 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 48)).det = 0) :
    Has 48 0 r := by
  refine p.certifies 48 0 full tail ?_ r zero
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

end Project096

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
