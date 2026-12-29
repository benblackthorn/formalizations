module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project171

private def p : Plan where
  transform := Matrix.of
    ![![52760,83722,76592,72922,70056,77804,57003,38663],
      ![37678,44453,78820,93457,35710,35493,94000,14748],
      ![73438,99394,17711,24857,23577,58971,30028,88923],
      ![30041,42635,52234,63669,2609,98432,64039,39734],
      ![13688,69572,75112,38356,18178,61448,89192,66756],
      ![28857,41032,41283,42102,6479,21197,34598,23784],
      ![21985,43869,46828,65203,67078,64910,62440,9509],
      ![41527,75278,11384,99389,76286,81700,68655,17856]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![10443,47081,50167,97826,22748],
       ![10910,95197,75881,72101,19755],
       ![39218,27090,49118,68034,86649],
       ![52489,44673,75259,61805,440],
       ![80915,60999,3891,95710,63712],
       ![6006,24932,45656,4487,6677]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 85 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 85 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 85 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 85 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 85 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 85 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 85 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 85 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 85 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 85 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 85 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 85 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 85 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 85 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 85 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 85 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 85 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 85 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 85 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 85 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 85 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 85 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 85 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 85 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 85 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 85 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 85 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 85 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 85 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 85 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 85 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 85 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 85 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 85 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 85 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 85 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 85 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 85 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 85 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 85 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 85 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 85 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 85 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 85 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 85)).det = 0) :
    Has 85 1 r := by
  refine p.certifies 85 1 full tail ?_ r zero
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

end Project171

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
