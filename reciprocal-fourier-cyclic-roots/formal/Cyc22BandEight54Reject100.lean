module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project100

private def p : Plan where
  transform := Matrix.of
    ![![7644,65473,58757,16475,72561,79882,81280,77171],
      ![67429,96615,21790,64109,93502,66658,84528,97208],
      ![4967,67744,27087,55405,7440,37638,12526,77037],
      ![69947,70141,92348,63993,26479,65800,21648,48557],
      ![68648,72883,20777,23429,58567,56432,35897,82619],
      ![6168,56722,72286,40296,99282,91968,577,35820],
      ![91652,98512,97440,45127,2351,30291,39761,68431],
      ![83510,71856,9479,91130,39782,71286,23756,13112]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![64478,68129,29432,94820,17384],
       ![71175,21029,24760,29037,68193],
       ![76104,2287,96148,69599,6784],
       ![19269,35390,94470,92884,82635],
       ![47611,40750,25025,99456,21736],
       ![21335,32396,30137,14167,3249]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 236 else 0

private theorem full (x : Fin 11) : p.longOK 50 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 50 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 50 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 50 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 50 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 50 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 50 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 50 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 50 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 50 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 50 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 50 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 50 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 50 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 50 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 50 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 50 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 50 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 50 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 50 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 50 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 50 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 50 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 50 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 50 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 50 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 50 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 50 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 50 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 50 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 50 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 50 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 50 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 50 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 50 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 50 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 50 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 50 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 50 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 50 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 50 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 50 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 50 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 50 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 50)).det = 0) :
    Has 50 0 r := by
  refine p.certifies 50 0 full tail ?_ r zero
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

end Project100

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
