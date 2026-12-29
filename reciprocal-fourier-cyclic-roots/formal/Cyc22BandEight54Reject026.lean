module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project026

private def p : Plan where
  transform := Matrix.of
    ![![62945,57824,30359,35522,12029,63767,84731,52788],
      ![42415,26539,59544,59074,11238,5800,79274,16089],
      ![47346,10485,68558,64635,29458,57862,58935,62685],
      ![97272,5143,41521,40751,47266,22558,77033,68420],
      ![19581,43908,47969,62518,37997,63475,1020,23505],
      ![79003,56060,86701,58496,77572,5577,3840,32715],
      ![43471,77237,54148,31894,47891,57778,69344,18201],
      ![7932,22777,11164,47074,36522,23156,25787,25570]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![23630,31390,90088,80188,80985],
       ![23215,10578,70783,15224,69987],
       ![59308,49428,96741,70886,17467],
       ![95419,49981,38816,46565,43925],
       ![19001,75792,77353,48233,88275],
       ![71857,18930,60158,29654,31661]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 199 else 0

private theorem full (x : Fin 11) : p.longOK 13 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 13 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 13 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 13 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 13 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 13 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 13 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 13 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 13 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 13 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 13 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 13 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 13 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 13 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 13 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 13 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 13 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 13 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 13 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 13 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 13 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 13 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 13 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 13 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 13 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 13 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 13 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 13 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 13 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 13 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 13 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 13 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 13 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 13 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 13 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 13 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 13 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 13 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 13 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 13 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 13 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 13 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 13 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 13 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 13)).det = 0) :
    Has 13 0 r := by
  refine p.certifies 13 0 full tail ?_ r zero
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

end Project026

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
