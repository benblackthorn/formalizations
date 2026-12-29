module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project154

private def p : Plan where
  transform := Matrix.of
    ![![39778,124,82424,81136,34300,59317,77826,628],
      ![29552,80020,11803,35132,79128,22996,37026,75622],
      ![43210,96858,53602,9559,94585,49544,27519,20769],
      ![37447,22980,52153,74155,91960,18130,57611,2972],
      ![15967,5883,71640,58043,61028,92272,47881,72407],
      ![59162,30911,28969,71944,93964,77769,50611,56579],
      ![70463,97440,30831,77368,84393,53564,34622,72327],
      ![4395,65748,68542,92618,60588,26372,66868,98660]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![50340,546,76826,74108,13080],
       ![12148,47121,91227,48773,7707],
       ![82148,35377,62424,12381,52859],
       ![17548,92680,35716,32902,33364],
       ![17683,8538,58353,41090,54579],
       ![95760,80432,63529,29254,9763]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 268 else 0

private theorem full (x : Fin 11) : p.longOK 77 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 77 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 77 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 77 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 77 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 77 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 77 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 77 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 77 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 77 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 77 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 77 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 77 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 77 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 77 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 77 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 77 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 77 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 77 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 77 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 77 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 77 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 77 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 77 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 77 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 77 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 77 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 77 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 77 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 77 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 77 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 77 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 77 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 77 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 77 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 77 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 77 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 77 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 77 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 77 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 77 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 77 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 77 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 77 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 77)).det = 0) :
    Has 77 0 r := by
  refine p.certifies 77 0 full tail ?_ r zero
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

end Project154

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
