module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project037

private def p : Plan where
  transform := Matrix.of
    ![![44906,15517,73580,75245,75292,49190,90836,75390],
      ![20087,78364,6705,89712,23945,30386,11928,38846],
      ![14258,1609,35149,37501,57376,62090,51529,40461],
      ![22575,99222,80816,60669,75436,91192,77918,92118],
      ![23642,62169,82995,67478,35456,18490,3868,5875],
      ![87296,26836,71760,58482,3288,2009,86577,63716],
      ![97296,90559,88003,3169,86169,74852,35504,24403],
      ![89905,25688,60947,7708,43002,71755,41804,59155]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![74501,45576,2393,62838,41652],
       ![72433,34153,74554,88323,89420],
       ![80418,99625,56521,46907,79910],
       ![29112,49559,36470,44361,20821],
       ![11502,57008,5599,90712,93682],
       ![26017,84747,33896,94589,2771]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 18 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 18 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 18 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 18 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 18 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 18 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 18 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 18 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 18 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 18 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 18 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 18 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 18 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 18 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 18 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 18 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 18 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 18 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 18 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 18 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 18 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 18 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 18 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 18 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 18 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 18 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 18 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 18 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 18 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 18 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 18 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 18 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 18 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 18 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 18 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 18 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 18 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 18 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 18 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 18 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 18 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 18 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 18 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 18 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 18)).det = 0) :
    Has 18 1 r := by
  refine p.certifies 18 1 full tail ?_ r zero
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

end Project037

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
