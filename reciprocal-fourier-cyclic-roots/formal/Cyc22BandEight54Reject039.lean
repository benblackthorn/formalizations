module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project039

private def p : Plan where
  transform := Matrix.of
    ![![93603,99174,43313,82667,31460,59186,57292,33261],
      ![60710,86603,1354,23538,52017,9627,8289,57835],
      ![20850,1536,89309,12813,35608,21803,38239,79815],
      ![43342,7583,12961,12609,67274,32149,21008,3056],
      ![51507,71297,93638,17068,33680,58669,60008,14097],
      ![21388,45228,38279,96515,48106,19074,67711,63663],
      ![41270,77171,83439,47027,18636,39065,45433,47923],
      ![67295,11372,37671,7736,13192,60400,1993,323]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![89792,18618,88829,70698,64803],
       ![64019,86208,50687,42042,54561],
       ![76165,36250,11542,76128,55282],
       ![84152,9345,80255,46679,20700],
       ![9518,24370,94667,93910,4425],
       ![6049,16203,50471,79924,46297]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 19 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 19 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 19 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 19 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 19 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 19 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 19 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 19 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 19 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 19 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 19 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 19 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 19 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 19 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 19 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 19 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 19 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 19 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 19 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 19 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 19 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 19 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 19 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 19 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 19 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 19 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 19 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 19 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 19 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 19 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 19 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 19 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 19 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 19 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 19 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 19 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 19 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 19 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 19 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 19 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 19 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 19 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 19 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 19 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 19)).det = 0) :
    Has 19 1 r := by
  refine p.certifies 19 1 full tail ?_ r zero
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

end Project039

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
