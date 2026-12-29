module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project030

private def p : Plan where
  transform := Matrix.of
    ![![55231,86909,73256,87033,9206,71856,94035,22430],
      ![32804,53487,76957,59407,43453,32652,63159,38045],
      ![54163,56917,81887,88679,57184,83538,52275,25312],
      ![7789,2669,67873,64854,90139,61932,90504,14204],
      ![29107,73756,58955,46593,34502,24555,80378,52118],
      ![68559,45218,59407,18291,13580,40856,36309,17753],
      ![39957,96880,16744,33978,98633,5469,54273,54030],
      ![12364,84119,64876,1129,53267,79106,29022,76081]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![46714,31633,12209,52286,62448],
       ![84134,76229,27267,8291,55630],
       ![8654,32738,49910,15371,28494],
       ![76604,24410,98019,73766,16706],
       ![98057,11741,14967,36989,70809],
       ![93395,79310,3497,70722,67160]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 201 else 0

private theorem full (x : Fin 11) : p.longOK 15 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 15 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 15 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 15 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 15 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 15 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 15 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 15 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 15 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 15 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 15 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 15 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 15 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 15 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 15 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 15 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 15 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 15 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 15 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 15 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 15 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 15 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 15 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 15 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 15 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 15 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 15 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 15 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 15 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 15 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 15 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 15 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 15 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 15 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 15 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 15 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 15 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 15 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 15 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 15 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 15 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 15 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 15 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 15 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 15)).det = 0) :
    Has 15 0 r := by
  refine p.certifies 15 0 full tail ?_ r zero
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

end Project030

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
