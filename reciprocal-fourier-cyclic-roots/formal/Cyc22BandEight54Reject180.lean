module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project180

private def p : Plan where
  transform := Matrix.of
    ![![63609,35546,24666,29641,5991,16263,17081,76829],
      ![26924,67010,36921,49458,88243,39334,64744,32821],
      ![72027,38124,45820,13453,38542,7679,585,6865],
      ![87418,59302,92575,7439,67206,86711,17581,83467],
      ![20240,53011,14909,29017,96504,50197,37250,98053],
      ![90944,82148,73043,18463,23956,8151,23773,64322],
      ![95980,21481,70331,67314,82973,45684,90491,71776],
      ![42814,43342,41699,85188,96540,45954,48468,65822]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![61254,13795,49782,12638,6996],
       ![33626,34199,69754,12855,71505],
       ![78323,14595,37526,59623,11177],
       ![40681,74666,20044,95428,55212],
       ![20517,21976,52625,87734,68296],
       ![65571,40750,70241,31694,86786]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 132 else
    if x = 47 then 133 else
    if x = 60 then 134 else
    if x = 67 then 135 else
    if x = 102 then 136 else
    if x = 115 then 137 else
    if x = 122 then 138 else
    if x = 149 then 139 else
    if x = 156 then 140 else
    if x = 175 then 141 else 0

private theorem full (x : Fin 11) : p.longOK 90 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 90 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 90 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 90 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 90 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 90 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 90 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 90 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 90 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 90 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 90 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 90 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 90 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 90 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 90 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 90 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 90 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 90 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 90 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 90 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 90 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 90 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 90 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 90 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 90 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 90 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 90 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 90 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 90 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 90 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 90 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 90 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 90 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 90 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 90 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 90 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 90 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 90 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 90 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 90 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 90 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 90 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 90 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 90 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 90)).det = 0) :
    Has 90 0 r := by
  refine p.certifies 90 0 full tail ?_ r zero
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

end Project180

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
