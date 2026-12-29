module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project092

private def p : Plan where
  transform := Matrix.of
    ![![6952,89786,56220,17913,66877,52119,75910,77983],
      ![63898,9126,52774,39587,60014,91355,46420,96089],
      ![97583,77323,10676,69022,10346,58155,75979,36651],
      ![81545,23747,80312,73460,62745,48349,1673,89250],
      ![33805,32604,95504,88302,9399,82437,14200,79521],
      ![23722,12385,61557,72077,1922,39380,29544,3259],
      ![26387,95289,60153,82686,40712,39823,9152,77811],
      ![66073,59704,82759,56908,47958,88337,47095,39391]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![11883,83946,64032,44003,99365],
       ![25050,91310,74927,88558,36709],
       ![84902,55334,72008,36867,66680],
       ![26977,72115,69365,17176,58931],
       ![53486,32811,19691,11747,6787],
       ![97674,64447,99940,1630,31500]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 232 else 0

private theorem full (x : Fin 11) : p.longOK 46 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 46 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 46 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 46 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 46 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 46 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 46 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 46 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 46 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 46 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 46 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 46 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 46 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 46 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 46 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 46 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 46 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 46 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 46 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 46 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 46 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 46 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 46 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 46 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 46 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 46 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 46 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 46 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 46 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 46 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 46 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 46 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 46 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 46 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 46 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 46 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 46 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 46 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 46 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 46 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 46 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 46 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 46 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 46 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 46)).det = 0) :
    Has 46 0 r := by
  refine p.certifies 46 0 full tail ?_ r zero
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

end Project092

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
