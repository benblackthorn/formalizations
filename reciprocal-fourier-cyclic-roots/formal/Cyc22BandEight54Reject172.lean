module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project172

private def p : Plan where
  transform := Matrix.of
    ![![25170,25813,79834,23035,55641,25790,53695,4830],
      ![81448,54016,9003,14662,41300,35401,43260,43260],
      ![61984,78025,84048,48248,95721,38710,91852,91852],
      ![81376,42128,27097,14046,7320,50086,11175,60040],
      ![1825,4431,74554,86546,87411,73390,54270,3144],
      ![93408,744,13398,41494,50046,42834,3589,3589],
      ![51743,66668,20612,23376,56356,81128,280,280],
      ![3011,28148,91418,48566,6169,52625,41852,92978]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![30774,69217,27754,39180,16450],
       ![84972,62001,61669,65262,18038],
       ![18520,35460,84513,97370,18038],
       ![55388,85431,98620,23521,55870],
       ![94109,38962,49529,35701,61052],
       ![16209,8901,77878,38938,30533]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 112 else
    if x = 47 then 113 else
    if x = 60 then 114 else
    if x = 67 then 115 else
    if x = 102 then 116 else
    if x = 115 then 117 else
    if x = 122 then 118 else
    if x = 149 then 119 else
    if x = 156 then 120 else
    if x = 175 then 121 else 0

private theorem full (x : Fin 11) : p.longOK 86 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 86 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 86 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 86 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 86 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 86 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 86 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 86 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 86 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 86 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 86 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 86 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 86 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 86 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 86 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 86 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 86 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 86 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 86 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 86 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 86 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 86 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 86 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 86 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 86 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 86 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 86 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 86 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 86 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 86 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 86 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 86 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 86 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 86 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 86 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 86 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 86 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 86 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 86 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 86 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 86 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 86 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 86 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 86 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 86)).det = 0) :
    Has 86 0 r := by
  refine p.certifies 86 0 full tail ?_ r zero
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

end Project172

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
