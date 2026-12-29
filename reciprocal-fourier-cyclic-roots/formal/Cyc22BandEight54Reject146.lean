module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project146

private def p : Plan where
  transform := Matrix.of
    ![![39414,99437,48446,46852,9894,30413,50230,59886],
      ![32765,20611,64079,14890,71590,6652,30319,73768],
      ![59035,81950,53989,80282,42504,40446,58605,95627],
      ![18773,97975,33468,57958,75994,72476,60828,70692],
      ![56793,13440,29360,66854,84610,64787,13815,51305],
      ![92127,32696,19074,50954,74976,13760,38536,37582],
      ![16639,49212,20206,28871,87524,71392,99427,62275],
      ![84419,4643,31351,53303,52863,47,48204,48820]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![79069,14841,79689,63553,19270],
       ![53778,3256,45850,98106,12300],
       ![29970,43968,12612,78519,10867],
       ![49126,84767,10711,24939,31223],
       ![815,59270,43198,76682,83258],
       ![87214,93870,7921,58164,43063]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 263 else 0

private theorem full (x : Fin 11) : p.longOK 73 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 73 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 73 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 73 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 73 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 73 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 73 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 73 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 73 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 73 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 73 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 73 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 73 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 73 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 73 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 73 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 73 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 73 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 73 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 73 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 73 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 73 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 73 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 73 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 73 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 73 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 73 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 73 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 73 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 73 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 73 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 73 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 73 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 73 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 73 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 73 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 73 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 73 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 73 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 73 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 73 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 73 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 73 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 73 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 73)).det = 0) :
    Has 73 0 r := by
  refine p.certifies 73 0 full tail ?_ r zero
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

end Project146

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
