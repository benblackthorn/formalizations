module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project170

private def p : Plan where
  transform := Matrix.of
    ![![55134,34242,14115,48199,62666,15382,54890,83324],
      ![19321,65314,98450,13596,28663,9380,3554,15436],
      ![66025,60885,85921,74388,51847,18865,38345,76286],
      ![9507,39541,1496,63799,56806,6369,3202,24936],
      ![74527,28800,22015,98801,39409,67179,75807,44695],
      ![6087,64179,93036,46171,92990,29365,40228,567],
      ![59672,84573,32776,93724,1619,45421,4305,56624],
      ![9701,22430,52155,61277,65964,8021,79642,98096]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![77102,19688,40927,21673,41703],
       ![63857,39832,40473,73587,99317],
       ![17245,90745,19844,31749,8078],
       ![40344,13918,37322,84944,37954],
       ![72359,3642,65152,1490,79857],
       ![29065,32156,96254,86529,33063]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 276 else 0

private theorem full (x : Fin 11) : p.longOK 85 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 85 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 85 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 85 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 85 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 85 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 85 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 85 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 85 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 85 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 85 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 85 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 85 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 85 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 85 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 85 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 85 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 85 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 85 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 85 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 85 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 85 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 85 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 85 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 85 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 85 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 85 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 85 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 85 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 85 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 85 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 85 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 85 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 85 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 85 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 85 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 85 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 85 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 85 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 85 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 85 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 85 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 85 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 85 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 85)).det = 0) :
    Has 85 0 r := by
  refine p.certifies 85 0 full tail ?_ r zero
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

end Project170

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
