module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project024

private def p : Plan where
  transform := Matrix.of
    ![![15995,16714,59101,56764,99361,71745,6210,74075],
      ![92054,28441,80008,32068,55484,1624,98745,11540],
      ![53745,18248,53657,27972,5143,13687,81318,46203],
      ![88184,36588,7216,83178,39994,62931,13709,68164],
      ![72195,75295,26219,24193,1421,74393,74588,51660],
      ![80539,77794,99671,90860,99270,50076,99190,2546],
      ![72295,82997,26353,66460,9899,74539,35356,32065],
      ![24949,63887,47739,18469,89392,50969,90839,13720]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![19896,99895,58048,71687,74731],
       ![77812,76555,11686,54402,45014],
       ![17324,65084,37714,83049,92414],
       ![20135,33106,5212,66466,29239],
       ![42987,47786,15855,52413,34447],
       ![97781,61409,21640,96404,17197]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 198 else 0

private theorem full (x : Fin 11) : p.longOK 12 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 12 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 12 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 12 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 12 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 12 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 12 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 12 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 12 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 12 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 12 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 12 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 12 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 12 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 12 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 12 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 12 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 12 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 12 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 12 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 12 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 12 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 12 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 12 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 12 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 12 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 12 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 12 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 12 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 12 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 12 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 12 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 12 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 12 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 12 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 12 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 12 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 12 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 12 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 12 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 12 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 12 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 12 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 12 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 12)).det = 0) :
    Has 12 0 r := by
  refine p.certifies 12 0 full tail ?_ r zero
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

end Project024

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
