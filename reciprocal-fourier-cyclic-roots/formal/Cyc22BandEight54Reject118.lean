module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project118

private def p : Plan where
  transform := Matrix.of
    ![![11280,32324,64360,86373,78403,91437,14667,66645],
      ![49136,96416,37092,36393,56701,96621,4933,74193],
      ![44784,39371,37355,54873,2567,93875,22719,62356],
      ![44787,31871,61175,22343,62311,68036,57672,96779],
      ![42986,82272,71627,27741,77300,98263,86153,17518],
      ![36216,58565,43187,63575,87582,72732,23733,92669],
      ![70932,82582,31681,56695,1421,10172,82057,51091],
      ![99844,76554,53487,51971,33679,68810,8039,38704]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![16189,26900,72750,7139,12323],
       ![91709,59016,98881,22303,54232],
       ![66937,53696,73779,41093,35013],
       ![1382,86076,81718,87358,84013],
       ![67783,98847,36159,54502,15653],
       ![28863,80501,24645,92755,49119]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 247 else 0

private theorem full (x : Fin 11) : p.longOK 59 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 59 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 59 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 59 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 59 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 59 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 59 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 59 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 59 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 59 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 59 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 59 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 59 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 59 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 59 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 59 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 59 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 59 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 59 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 59 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 59 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 59 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 59 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 59 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 59 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 59 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 59 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 59 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 59 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 59 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 59 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 59 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 59 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 59 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 59 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 59 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 59 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 59 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 59 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 59 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 59 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 59 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 59 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 59 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 59)).det = 0) :
    Has 59 0 r := by
  refine p.certifies 59 0 full tail ?_ r zero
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

end Project118

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
