module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project130

private def p : Plan where
  transform := Matrix.of
    ![![44080,81882,64811,54675,78884,45419,20485,71611],
      ![91513,21258,91598,65688,66957,29959,51642,51642],
      ![87517,97288,31208,33633,27141,25595,73467,73467],
      ![26868,99545,12365,45986,27000,49014,54388,3262],
      ![98119,23399,68322,85680,47676,73433,93671,42545],
      ![56379,82132,37854,83721,28796,15260,74723,74723],
      ![68825,49635,73725,52306,25795,66176,820,820],
      ![26655,44816,20081,78266,97715,95108,30768,81894]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![89098,68885,52193,61621,31981],
       ![47797,96401,70288,73034,18900],
       ![83299,84733,10824,31106,73909],
       ![51419,34137,80532,87764,60809],
       ![33314,85292,7792,8668,62211],
       ![95036,30515,78343,37779,52162]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 10 else
    if x = 47 then 11 else
    if x = 60 then 12 else
    if x = 67 then 13 else
    if x = 102 then 14 else
    if x = 115 then 15 else
    if x = 122 then 16 else
    if x = 149 then 17 else
    if x = 156 then 18 else
    if x = 175 then 19 else
    if x = 269 then 20 else
    if x = 402 then 21 else 0

private theorem full (x : Fin 11) : p.longOK 65 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 65 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 65 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 65 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 65 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 65 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 65 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 65 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 65 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 65 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 65 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 65 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 65 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 65 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 65 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 65 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 65 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 65 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 65 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 65 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 65 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 65 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 65 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 65 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 65 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 65 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 65 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 65 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 65 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 65 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 65 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 65 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 65 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 65 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 65 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 65 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 65 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 65 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 65 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 65 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 65 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 65 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 65 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 65 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 65)).det = 0) :
    Has 65 0 r := by
  refine p.certifies 65 0 full tail ?_ r zero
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

end Project130

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
