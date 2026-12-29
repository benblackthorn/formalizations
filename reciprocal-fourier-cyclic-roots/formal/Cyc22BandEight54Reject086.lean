module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project086

private def p : Plan where
  transform := Matrix.of
    ![![99641,37898,39346,59716,78009,93841,93134,46353],
      ![54553,53101,27452,39519,85428,12098,68250,13043],
      ![36348,41785,30696,6210,80062,14240,12428,26411],
      ![59436,67198,2497,94537,56474,29808,26170,14184],
      ![40475,41397,99411,50544,71505,47692,77548,40933],
      ![54648,77691,89334,62508,37080,50063,98954,40345],
      ![9873,32990,95415,87070,28566,33784,5667,28786],
      ![44991,47904,15813,99851,62831,18447,17813,89918]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![89684,30839,54580,88406,92636],
       ![95215,22635,89185,45603,88920],
       ![30317,23061,45790,84351,86791],
       ![95559,89164,14678,89022,15150],
       ![39929,44791,42172,19389,13769],
       ![49259,89482,53567,73192,2706]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 229 else 0

private theorem full (x : Fin 11) : p.longOK 43 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 43 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 43 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 43 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 43 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 43 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 43 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 43 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 43 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 43 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 43 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 43 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 43 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 43 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 43 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 43 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 43 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 43 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 43 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 43 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 43 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 43 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 43 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 43 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 43 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 43 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 43 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 43 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 43 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 43 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 43 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 43 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 43 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 43 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 43 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 43 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 43 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 43 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 43 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 43 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 43 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 43 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 43 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 43 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 43)).det = 0) :
    Has 43 0 r := by
  refine p.certifies 43 0 full tail ?_ r zero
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

end Project086

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
