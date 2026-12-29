module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project160

private def p : Plan where
  transform := Matrix.of
    ![![61617,75102,46134,91862,28468,71663,97764,33765],
      ![2219,410,39745,31464,55622,96468,12021,20971],
      ![30200,15230,88608,83557,79936,81646,62305,53589],
      ![55951,9249,25495,93090,35956,201,27892,91657],
      ![25670,53748,76588,15977,86854,79690,17582,61573],
      ![22636,34791,7587,32568,27490,63865,95014,66184],
      ![15,77258,4237,36986,78401,49947,77440,69510],
      ![1675,34185,11579,14460,7237,56475,9946,2715]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![2696,83191,77410,88084,16303],
       ![29875,78695,8697,62986,77633],
       ![19496,74823,63180,55798,12673],
       ![11186,70596,84077,33513,37851],
       ![52366,90298,81971,22477,81537],
       ![66759,93633,27177,12879,29459]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 271 else 0

private theorem full (x : Fin 11) : p.longOK 80 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 80 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 80 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 80 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 80 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 80 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 80 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 80 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 80 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 80 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 80 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 80 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 80 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 80 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 80 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 80 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 80 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 80 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 80 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 80 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 80 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 80 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 80 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 80 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 80 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 80 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 80 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 80 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 80 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 80 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 80 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 80 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 80 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 80 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 80 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 80 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 80 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 80 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 80 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 80 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 80 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 80 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 80 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 80 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 80)).det = 0) :
    Has 80 0 r := by
  refine p.certifies 80 0 full tail ?_ r zero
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

end Project160

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
