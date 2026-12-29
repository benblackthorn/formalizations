module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project112

private def p : Plan where
  transform := Matrix.of
    ![![35935,56891,43427,70159,28887,81490,15726,87273],
      ![39047,17253,59934,92968,8961,22116,16527,25174],
      ![99989,37868,82268,21250,95548,29674,30274,34994],
      ![75007,87970,14353,15605,66586,16707,37464,52541],
      ![35782,63293,57555,15783,19248,48444,92736,78770],
      ![46818,8182,92806,40411,29947,66706,80728,16231],
      ![38053,14846,5021,1963,79294,21883,83494,37576],
      ![29334,13670,44600,41834,71493,12953,43015,67405]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![60617,898,53071,33916,78813],
       ![58650,83406,64141,78908,33458],
       ![20249,59445,82619,1936,43256],
       ![99070,34367,40230,59225,53065],
       ![60841,91275,18026,71276,48718],
       ![545,30581,41885,54711,42662]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 242 else 0

private theorem full (x : Fin 11) : p.longOK 56 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 56 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 56 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 56 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 56 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 56 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 56 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 56 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 56 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 56 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 56 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 56 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 56 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 56 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 56 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 56 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 56 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 56 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 56 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 56 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 56 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 56 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 56 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 56 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 56 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 56 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 56 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 56 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 56 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 56 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 56 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 56 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 56 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 56 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 56 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 56 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 56 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 56 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 56 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 56 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 56 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 56 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 56 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 56 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 56)).det = 0) :
    Has 56 0 r := by
  refine p.certifies 56 0 full tail ?_ r zero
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

end Project112

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
