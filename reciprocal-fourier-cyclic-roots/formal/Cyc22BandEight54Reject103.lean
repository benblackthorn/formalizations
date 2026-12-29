module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project103

private def p : Plan where
  transform := Matrix.of
    ![![93657,39324,4749,29856,13716,91216,40392,12983],
      ![10652,86605,36185,88957,41770,42343,7349,28209],
      ![31437,77303,32508,63107,95422,52912,55492,5251],
      ![93119,11564,8059,30774,35853,44464,17964,70430],
      ![84646,5273,48178,51821,90898,93309,79555,87595],
      ![55417,60201,8823,59018,50509,31626,13292,24893],
      ![38478,45681,82272,25041,76437,47799,8880,36244],
      ![92550,74013,79199,51390,95350,96286,77049,34368]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![65766,67771,15689,42621,29990],
       ![93282,43263,12772,24123,72812],
       ![45920,10085,43634,81491,66913],
       ![454,3189,91417,79839,26179],
       ![89684,69636,30588,18351,91337],
       ![4866,6037,5881,53547,12741]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 51 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 51 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 51 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 51 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 51 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 51 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 51 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 51 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 51 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 51 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 51 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 51 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 51 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 51 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 51 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 51 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 51 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 51 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 51 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 51 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 51 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 51 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 51 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 51 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 51 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 51 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 51 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 51 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 51 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 51 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 51 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 51 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 51 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 51 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 51 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 51 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 51 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 51 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 51 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 51 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 51 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 51 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 51 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 51 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 51)).det = 0) :
    Has 51 1 r := by
  refine p.certifies 51 1 full tail ?_ r zero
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

end Project103

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
