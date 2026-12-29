module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project077

private def p : Plan where
  transform := Matrix.of
    ![![71240,98679,22045,36591,91851,19227,14477,86720],
      ![83564,1613,99706,13406,30882,55256,2968,70956],
      ![23874,95322,49252,21857,16414,23379,63686,19663],
      ![71495,22163,14527,75421,14053,71949,84295,41415],
      ![65227,37010,21707,92419,94446,5230,8073,97523],
      ![18023,46664,15740,82783,77238,56159,11703,72595],
      ![48704,49167,60678,8605,95880,33587,37789,91667],
      ![17838,49346,16318,68882,79191,35186,76982,19416]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![47005,47555,88060,93051,52715],
       ![3415,39833,17442,96095,29423],
       ![80160,80035,14146,93956,32520],
       ![14193,72683,47093,97180,67194],
       ![25016,16370,96639,79964,82195],
       ![47752,50642,75387,56407,74921]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 38 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 38 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 38 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 38 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 38 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 38 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 38 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 38 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 38 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 38 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 38 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 38 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 38 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 38 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 38 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 38 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 38 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 38 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 38 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 38 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 38 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 38 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 38 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 38 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 38 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 38 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 38 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 38 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 38 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 38 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 38 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 38 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 38 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 38 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 38 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 38 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 38 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 38 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 38 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 38 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 38 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 38 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 38 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 38 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 38)).det = 0) :
    Has 38 1 r := by
  refine p.certifies 38 1 full tail ?_ r zero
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

end Project077

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
