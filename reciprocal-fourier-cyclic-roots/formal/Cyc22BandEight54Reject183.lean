module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project183

private def p : Plan where
  transform := Matrix.of
    ![![10887,84149,6602,83953,76814,98507,19895,53384],
      ![70602,52895,25559,35531,69298,61307,81145,45910],
      ![82967,94467,16035,62425,6437,11078,63652,17643],
      ![99417,11871,75188,36324,25148,13731,65763,35117],
      ![73413,19776,42347,51054,68178,14990,68685,49773],
      ![84558,95341,61936,31596,32858,79859,81198,92732],
      ![94380,89981,93189,6943,48946,79336,38702,80201],
      ![83723,51475,79108,92138,72285,41156,80915,25204]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![87561,73069,40091,1534,46232],
       ![16671,91789,85124,32467,32131],
       ![92260,7556,5843,63135,17408],
       ![86402,38248,13103,82660,61263],
       ![1618,8791,81650,68113,86149],
       ![15460,80519,74161,52063,56789]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 91 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 91 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 91 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 91 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 91 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 91 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 91 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 91 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 91 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 91 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 91 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 91 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 91 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 91 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 91 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 91 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 91 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 91 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 91 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 91 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 91 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 91 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 91 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 91 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 91 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 91 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 91 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 91 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 91 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 91 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 91 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 91 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 91 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 91 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 91 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 91 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 91 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 91 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 91 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 91 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 91 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 91 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 91 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 91 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 91)).det = 0) :
    Has 91 1 r := by
  refine p.certifies 91 1 full tail ?_ r zero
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

end Project183

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
