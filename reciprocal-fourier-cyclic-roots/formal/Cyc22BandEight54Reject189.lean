module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project189

private def p : Plan where
  transform := Matrix.of
    ![![94017,80077,97308,5326,33158,62444,98684,56304],
      ![751,78677,10366,11892,57810,23786,77872,95712],
      ![6880,74342,35820,8308,6664,11737,26723,39796],
      ![78079,27545,87410,25253,77156,57747,48276,83025],
      ![40800,49319,79605,24178,44653,19146,41813,19694],
      ![87886,42246,48148,2608,38855,30864,603,65293],
      ![77696,98212,97181,35164,62253,5779,76496,83911],
      ![13856,49537,44117,87253,79415,88470,29497,56220]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![83931,16393,44889,88949,22830],
       ![85096,8629,87833,72654,96551],
       ![37221,56429,30784,31652,64032],
       ![36687,64462,52358,89239,9876],
       ![93985,92334,23365,28309,82530],
       ![63043,61725,60743,89160,24153]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 94 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 94 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 94 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 94 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 94 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 94 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 94 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 94 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 94 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 94 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 94 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 94 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 94 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 94 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 94 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 94 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 94 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 94 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 94 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 94 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 94 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 94 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 94 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 94 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 94 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 94 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 94 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 94 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 94 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 94 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 94 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 94 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 94 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 94 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 94 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 94 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 94 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 94 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 94 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 94 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 94 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 94 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 94 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 94 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 94)).det = 0) :
    Has 94 1 r := by
  refine p.certifies 94 1 full tail ?_ r zero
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

end Project189

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
