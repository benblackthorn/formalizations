module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project173

private def p : Plan where
  transform := Matrix.of
    ![![55180,71933,49100,11363,25946,97283,62034,42129],
      ![35264,89417,20991,50063,95107,46184,39354,22771],
      ![60466,16744,9150,86958,94203,1518,29777,87892],
      ![12042,84968,55537,76048,27976,35837,41883,55234],
      ![88478,57491,50887,97407,33787,86027,749,87591],
      ![9824,43578,10343,84328,66453,83584,10740,37695],
      ![13907,47805,91557,4513,18520,37836,94421,27653],
      ![24813,88019,12408,89275,37972,11695,21015,38999]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![30534,46486,4451,16449,16210],
       ![8044,95299,18279,98560,41101],
       ![34970,56119,61052,18038,34488],
       ![38938,64772,22090,2862,39420],
       ![71046,5664,92919,2403,37989],
       ![16449,31632,1190,61669,30773]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 424 then 277 else
    if x = 431 then 278 else 0

private theorem full (x : Fin 11) : p.longOK 86 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 86 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 86 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 86 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 86 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 86 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 86 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 86 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 86 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 86 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 86 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 86 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 86 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 86 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 86 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 86 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 86 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 86 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 86 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 86 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 86 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 86 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 86 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 86 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 86 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 86 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 86 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 86 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 86 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 86 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 86 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 86 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 86 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 86 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 86 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 86 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 86 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 86 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 86 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 86 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 86 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 86 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 86 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 86 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 86)).det = 0) :
    Has 86 1 r := by
  refine p.certifies 86 1 full tail ?_ r zero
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

end Project173

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
