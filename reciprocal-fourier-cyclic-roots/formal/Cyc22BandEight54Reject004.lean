module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project004

private def p : Plan where
  transform := Matrix.of
    ![![93625,98963,39867,47734,69780,4577,62685,82725],
      ![70526,4888,30221,31724,62623,82647,74893,42442],
      ![63878,61858,10203,72193,91841,46980,89987,63015],
      ![21949,34273,19700,48331,75729,15783,72408,11800],
      ![50284,68329,78962,99811,52583,76553,28911,44522],
      ![54624,81569,1895,80680,81205,75785,62123,62074],
      ![76096,66679,98341,54791,4066,94968,14835,90179],
      ![68974,83396,20784,64691,62128,2671,94113,3207]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![4168,18608,74112,16412,86683],
       ![19852,55926,94778,49108,80310],
       ![65669,51448,86745,45733,50379],
       ![61434,72473,34636,44863,86568],
       ![53489,13050,41351,65964,26129],
       ![78503,28850,75577,1040,16013]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 186 else 0

private theorem full (x : Fin 11) : p.longOK 2 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 2 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 2 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 2 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 2 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 2 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 2 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 2 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 2 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 2 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 2 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 2 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 2 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 2 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 2 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 2 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 2 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 2 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 2 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 2 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 2 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 2 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 2 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 2 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 2 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 2 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 2 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 2 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 2 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 2 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 2 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 2 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 2 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 2 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 2 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 2 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 2 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 2 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 2 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 2 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 2 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 2 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 2 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 2 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 2)).det = 0) :
    Has 2 0 r := by
  refine p.certifies 2 0 full tail ?_ r zero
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

end Project004

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
