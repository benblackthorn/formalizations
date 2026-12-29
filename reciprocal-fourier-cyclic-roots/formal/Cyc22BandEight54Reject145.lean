module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project145

private def p : Plan where
  transform := Matrix.of
    ![![52624,42636,15454,70450,88568,69394,40709,46056],
      ![19945,67823,11730,3253,45547,94529,51942,79829],
      ![31349,42888,89559,45444,69409,23039,83079,17566],
      ![14629,86245,3771,16879,3315,85481,1802,75969],
      ![22781,64121,82901,46044,35768,38426,45044,79642],
      ![64377,12433,890,36095,93503,7898,23662,34259],
      ![37247,5159,3370,82451,71113,38172,77292,30366],
      ![57022,78659,92298,99348,92732,43025,76434,36277]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![7181,66254,60777,50037,30632],
       ![19438,19807,46363,58062,54503],
       ![15817,62611,62211,26956,76994],
       ![37779,48203,33345,83858,76593],
       ![69729,74385,74754,36130,34664],
       ![50037,28712,22522,44929,26586]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 424 then 261 else
    if x = 431 then 262 else 0

private theorem full (x : Fin 11) : p.longOK 72 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 72 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 72 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 72 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 72 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 72 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 72 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 72 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 72 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 72 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 72 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 72 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 72 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 72 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 72 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 72 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 72 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 72 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 72 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 72 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 72 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 72 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 72 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 72 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 72 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 72 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 72 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 72 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 72 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 72 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 72 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 72 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 72 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 72 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 72 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 72 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 72 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 72 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 72 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 72 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 72 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 72 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 72 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 72 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 72)).det = 0) :
    Has 72 1 r := by
  refine p.certifies 72 1 full tail ?_ r zero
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

end Project145

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
