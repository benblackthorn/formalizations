module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project015

private def p : Plan where
  transform := Matrix.of
    ![![95790,40759,14167,97806,1456,35642,60368,53977],
      ![89291,46068,25645,54034,84935,71573,66022,62387],
      ![99958,82983,92548,78177,46298,9217,82054,8720],
      ![67214,35172,34021,68797,94769,64888,75992,59102],
      ![88894,41919,51844,31314,36007,48508,58333,43145],
      ![57068,52484,37610,46449,6371,53165,59113,87704],
      ![6139,50725,3599,88191,51328,7957,96756,95269],
      ![95593,49854,40539,35187,78800,9023,1317,89651]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![48804,38972,41194,98493,72511],
       ![23786,96904,85796,58860,34628],
       ![47007,66922,53392,40526,92127],
       ![17779,36289,76513,2763,66639],
       ![47158,90606,94800,57300,10110],
       ![47151,79809,74452,62476,36086]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 7 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 7 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 7 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 7 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 7 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 7 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 7 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 7 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 7 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 7 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 7 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 7 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 7 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 7 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 7 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 7 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 7 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 7 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 7 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 7 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 7 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 7 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 7 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 7 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 7 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 7 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 7 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 7 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 7 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 7 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 7 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 7 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 7 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 7 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 7 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 7 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 7 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 7 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 7 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 7 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 7 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 7 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 7 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 7 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 7)).det = 0) :
    Has 7 1 r := by
  refine p.certifies 7 1 full tail ?_ r zero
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

end Project015

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
