module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project013

private def p : Plan where
  transform := Matrix.of
    ![![10901,88301,52259,3147,95370,69876,62980,17131],
      ![40469,52007,14574,40988,51944,59057,95168,45757],
      ![98950,43426,96907,79038,81643,51147,63273,85562],
      ![32141,84429,16463,50583,16366,83510,87009,29463],
      ![8170,60466,69772,8733,2846,2083,51863,96040],
      ![29695,88620,61237,24453,95968,91793,51288,56901],
      ![40653,37235,63709,82411,75965,98642,60335,41005],
      ![38995,45471,25043,10620,79853,43847,28039,28105]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![39319,78838,7509,20080,54237],
       ![94898,28467,60400,25748,90461],
       ![12795,56853,35740,54514,40081],
       ![66511,88066,26534,21574,97289],
       ![80922,54202,23853,12354,28652],
       ![15326,30127,88403,96400,69718]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 6 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 6 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 6 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 6 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 6 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 6 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 6 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 6 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 6 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 6 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 6 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 6 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 6 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 6 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 6 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 6 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 6 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 6 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 6 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 6 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 6 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 6 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 6 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 6 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 6 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 6 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 6 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 6 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 6 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 6 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 6 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 6 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 6 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 6 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 6 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 6 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 6 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 6 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 6 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 6 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 6 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 6 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 6 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 6 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 6)).det = 0) :
    Has 6 1 r := by
  refine p.certifies 6 1 full tail ?_ r zero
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

end Project013

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
