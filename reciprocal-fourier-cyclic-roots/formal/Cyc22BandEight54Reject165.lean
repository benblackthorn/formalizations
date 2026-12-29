module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project165

private def p : Plan where
  transform := Matrix.of
    ![![74163,78694,35583,48149,63991,56428,25925,15721],
      ![6009,28007,56827,38776,67568,69500,14165,45478],
      ![37508,53229,88263,21593,84846,86519,87226,55474],
      ![27428,30740,74524,7209,84353,60940,94051,58361],
      ![50493,22101,11608,38334,50191,96585,32078,33413],
      ![15438,45070,77053,88732,54846,74134,58472,24309],
      ![12940,33740,11547,43723,4346,58347,29686,50251],
      ![75995,8392,44559,13457,89814,97493,58361,16966]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![90128,46148,30193,74721,28763],
       ![20031,2683,20368,98448,17847],
       ![2736,42341,19383,7443,882],
       ![7646,77049,74400,12259,9004],
       ![60044,72683,79107,76547,4740],
       ![19396,59068,76521,30554,38754]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 82 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 82 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 82 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 82 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 82 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 82 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 82 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 82 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 82 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 82 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 82 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 82 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 82 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 82 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 82 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 82 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 82 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 82 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 82 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 82 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 82 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 82 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 82 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 82 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 82 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 82 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 82 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 82 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 82 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 82 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 82 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 82 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 82 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 82 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 82 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 82 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 82 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 82 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 82 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 82 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 82 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 82 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 82 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 82 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 82)).det = 0) :
    Has 82 1 r := by
  refine p.certifies 82 1 full tail ?_ r zero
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

end Project165

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
