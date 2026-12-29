module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project179

private def p : Plan where
  transform := Matrix.of
    ![![92338,17006,32065,96720,65195,41455,63003,77315],
      ![14876,98087,67882,8824,13062,39679,42620,12940],
      ![56012,30881,87661,74656,39420,87651,65003,39864],
      ![65216,16921,7092,96394,35053,21986,760,92574],
      ![25863,76740,99004,39285,68497,64405,36918,79933],
      ![61656,11693,44797,85621,46902,23668,7787,22580],
      ![40552,71013,68506,31614,84087,83639,66423,38189],
      ![43452,77623,92948,66841,47748,37481,17459,36569]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![54054,26694,89181,49613,90798],
       ![20553,2929,1874,8224,93079],
       ![82024,5497,96462,36946,41695],
       ![49072,37307,38225,5858,89401],
       ![51924,85395,29262,80100,79389],
       ![42345,42159,44968,19240,5601]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 390 then 281 else 0

private theorem full (x : Fin 11) : p.longOK 89 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 89 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 89 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 89 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 89 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 89 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 89 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 89 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 89 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 89 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 89 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 89 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 89 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 89 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 89 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 89 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 89 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 89 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 89 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 89 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 89 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 89 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 89 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 89 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 89 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 89 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 89 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 89 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 89 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 89 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 89 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 89 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 89 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 89 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 89 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 89 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 89 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 89 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 89 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 89 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 89 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 89 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 89 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 89 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 89)).det = 0) :
    Has 89 1 r := by
  refine p.certifies 89 1 full tail ?_ r zero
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

end Project179

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
