module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project164

private def p : Plan where
  transform := Matrix.of
    ![![18716,20783,61015,90243,73964,60415,96700,12720],
      ![3104,83016,24513,57833,39684,97896,42669,99499],
      ![73202,12090,67948,27818,65181,21422,74000,39205],
      ![54965,84093,46506,24088,21153,70245,86604,48558],
      ![57582,92130,34972,78990,94442,45251,59760,854],
      ![36667,24813,41840,57045,77363,78152,42157,5397],
      ![66020,43962,57484,73428,16008,63017,90044,27138],
      ![89709,39077,65686,90510,12169,63557,8021,66602]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![82528,96003,85374,77648,54935],
       ![81824,27093,60653,18352,46556],
       ![28814,15865,54993,33791,58117],
       ![13738,32613,24537,48383,57282],
       ![72348,38282,22190,33496,93515],
       ![20720,90116,52225,88302,89558]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 273 else 0

private theorem full (x : Fin 11) : p.longOK 82 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 82 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 82 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 82 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 82 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 82 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 82 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 82 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 82 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 82 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 82 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 82 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 82 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 82 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 82 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 82 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 82 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 82 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 82 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 82 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 82 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 82 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 82 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 82 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 82 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 82 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 82 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 82 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 82 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 82 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 82 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 82 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 82 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 82 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 82 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 82 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 82 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 82 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 82 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 82 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 82 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 82 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 82 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 82 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 82)).det = 0) :
    Has 82 0 r := by
  refine p.certifies 82 0 full tail ?_ r zero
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

end Project164

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
