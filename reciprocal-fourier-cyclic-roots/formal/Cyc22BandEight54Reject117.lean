module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project117

private def p : Plan where
  transform := Matrix.of
    ![![77984,72358,72099,70960,22364,67260,14008,34515],
      ![49014,92254,78772,23032,41422,38605,11425,34482],
      ![76621,31368,54553,46943,89276,66733,94344,37693],
      ![55454,19320,71239,84716,48303,73328,68835,36878],
      ![48455,83718,63138,56092,61759,6473,54516,52190],
      ![72360,76468,75740,89770,39102,23015,21996,8456],
      ![74244,65180,30406,89834,46059,48354,68729,88649],
      ![45824,59289,54008,38608,51679,76196,66111,7110]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![78978,30053,58186,83299,9100],
       ![94773,82606,70511,47426,14700],
       ![15721,24293,63931,51816,81681],
       ![428,3614,90895,6428,76255],
       ![16418,95291,10478,92311,74359],
       ![26713,85094,552,35758,23289]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 58 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 58 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 58 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 58 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 58 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 58 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 58 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 58 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 58 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 58 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 58 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 58 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 58 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 58 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 58 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 58 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 58 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 58 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 58 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 58 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 58 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 58 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 58 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 58 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 58 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 58 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 58 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 58 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 58 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 58 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 58 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 58 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 58 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 58 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 58 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 58 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 58 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 58 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 58 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 58 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 58 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 58 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 58 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 58 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 58)).det = 0) :
    Has 58 1 r := by
  refine p.certifies 58 1 full tail ?_ r zero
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

end Project117

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
