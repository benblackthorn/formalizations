module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project157

private def p : Plan where
  transform := Matrix.of
    ![![71801,43762,52961,90863,2836,76332,88961,96930],
      ![35203,16266,84510,29115,81807,84070,43067,19773],
      ![70540,47797,52943,26587,99161,72059,79611,45367],
      ![37912,24770,89066,44865,41243,71366,55493,11006],
      ![15341,86360,14622,55292,47388,15046,55568,48397],
      ![90276,27986,70375,96143,75267,93028,60942,6095],
      ![57307,88051,96509,79536,23553,20110,1286,23587],
      ![21585,64972,38969,77554,28709,67944,15036,48818]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![50685,83520,8040,1326,14880],
       ![24645,25445,90708,23400,40671],
       ![64379,28179,54922,62157,928],
       ![82792,26512,58348,80955,98192],
       ![62518,85384,23252,45855,1686],
       ![83713,982,25562,94545,64937]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 78 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 78 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 78 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 78 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 78 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 78 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 78 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 78 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 78 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 78 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 78 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 78 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 78 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 78 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 78 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 78 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 78 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 78 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 78 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 78 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 78 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 78 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 78 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 78 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 78 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 78 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 78 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 78 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 78 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 78 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 78 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 78 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 78 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 78 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 78 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 78 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 78 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 78 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 78 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 78 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 78 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 78 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 78 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 78 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 78)).det = 0) :
    Has 78 1 r := by
  refine p.certifies 78 1 full tail ?_ r zero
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

end Project157

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
