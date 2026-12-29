module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project028

private def p : Plan where
  transform := Matrix.of
    ![![30377,93631,7576,61177,83501,85384,26796,11523],
      ![47418,94343,4969,54528,10736,9635,70875,7469],
      ![31288,59242,76582,75481,56599,76602,24771,99390],
      ![40904,52757,10864,8796,49146,78357,77540,81600],
      ![47451,70240,18623,84931,87818,37035,73701,80156],
      ![9213,41424,73434,54827,5855,50230,42719,22271],
      ![42519,59440,21043,1641,25737,78125,74484,96975],
      ![50804,28878,86882,58583,80572,84587,9078,580]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![31218,31852,50030,26742,1431],
       ![32291,28357,72696,41427,77202],
       ![83577,59646,71189,89635,43910],
       ![20462,38386,9625,60687,36872],
       ![3673,12542,5813,89195,67333],
       ![62934,59229,73964,65287,91816]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 200 else 0

private theorem full (x : Fin 11) : p.longOK 14 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 14 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 14 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 14 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 14 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 14 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 14 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 14 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 14 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 14 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 14 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 14 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 14 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 14 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 14 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 14 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 14 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 14 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 14 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 14 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 14 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 14 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 14 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 14 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 14 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 14 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 14 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 14 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 14 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 14 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 14 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 14 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 14 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 14 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 14 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 14 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 14 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 14 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 14 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 14 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 14 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 14 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 14 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 14 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 14)).det = 0) :
    Has 14 0 r := by
  refine p.certifies 14 0 full tail ?_ r zero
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

end Project028

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
