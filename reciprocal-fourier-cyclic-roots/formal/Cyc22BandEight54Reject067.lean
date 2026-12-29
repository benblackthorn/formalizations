module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project067

private def p : Plan where
  transform := Matrix.of
    ![![59585,28569,12537,31165,65927,68644,42148,86991],
      ![93604,84639,48452,76676,65964,2603,31828,34931],
      ![41765,21963,20781,43883,22257,80720,73015,96905],
      ![35526,79427,49805,27670,45300,98600,42901,96227],
      ![33034,4676,73486,90066,50282,57170,50660,43722],
      ![58225,74781,46217,95947,11250,17860,59501,9077],
      ![42105,7852,24271,95504,54682,23890,63863,36670],
      ![36121,98057,24424,39044,84302,50477,36048,95432]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![88638,53372,4744,28036,55160],
       ![55324,67095,53200,57109,52228],
       ![69811,61611,33998,47306,72746],
       ![3434,59420,8889,39812,74907],
       ![24996,40108,19229,51019,51402],
       ![21179,69802,88339,67506,46676]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 33 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 33 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 33 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 33 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 33 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 33 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 33 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 33 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 33 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 33 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 33 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 33 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 33 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 33 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 33 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 33 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 33 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 33 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 33 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 33 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 33 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 33 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 33 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 33 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 33 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 33 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 33 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 33 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 33 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 33 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 33 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 33 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 33 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 33 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 33 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 33 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 33 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 33 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 33 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 33 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 33 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 33 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 33 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 33 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 33)).det = 0) :
    Has 33 1 r := by
  refine p.certifies 33 1 full tail ?_ r zero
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

end Project067

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
