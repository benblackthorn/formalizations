module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project132

private def p : Plan where
  transform := Matrix.of
    ![![79989,5091,99677,46606,32689,71185,87505,34551],
      ![68798,1889,9401,32293,59476,78091,53556,43176],
      ![35478,23933,69791,84819,42429,79026,10952,33330],
      ![65713,69078,21113,36264,65388,21676,47969,88925],
      ![71663,3169,83788,12920,11984,75271,45145,5064],
      ![33020,35549,50814,41062,33725,34781,94818,96784],
      ![51900,18060,5916,37438,13424,52117,97515,32910],
      ![93395,43213,59464,8571,40858,87808,62495,65224]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![89176,11891,86490,16682,5695],
       ![68971,15945,93724,88275,7340],
       ![87936,8628,73493,9699,98906],
       ![36471,27008,50858,23509,69373],
       ![7769,84003,7740,99085,1826],
       ![9649,52506,87658,62722,16841]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 253 else 0

private theorem full (x : Fin 11) : p.longOK 66 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 66 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 66 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 66 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 66 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 66 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 66 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 66 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 66 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 66 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 66 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 66 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 66 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 66 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 66 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 66 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 66 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 66 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 66 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 66 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 66 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 66 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 66 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 66 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 66 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 66 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 66 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 66 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 66 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 66 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 66 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 66 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 66 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 66 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 66 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 66 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 66 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 66 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 66 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 66 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 66 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 66 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 66 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 66 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 66)).det = 0) :
    Has 66 0 r := by
  refine p.certifies 66 0 full tail ?_ r zero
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

end Project132

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
