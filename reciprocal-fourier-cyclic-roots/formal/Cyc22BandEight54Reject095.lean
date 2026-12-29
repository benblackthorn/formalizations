module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project095

private def p : Plan where
  transform := Matrix.of
    ![![29369,50299,16672,86988,41469,19767,52837,1109],
      ![74343,13814,19641,21057,11833,60240,51822,98311],
      ![30360,75520,19408,64203,36309,32595,99404,11693],
      ![97406,82583,44451,39703,13225,46735,61848,80037],
      ![50109,19349,13741,37762,97404,11476,7691,89128],
      ![20219,1675,59595,21207,30298,42472,25792,16865],
      ![87968,81619,1640,49989,27249,87448,72200,15792],
      ![10191,75105,24834,79055,42186,99231,28370,87029]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![15491,67864,46200,46239,38059],
       ![37631,72034,97122,95216,19601],
       ![51195,69129,61742,35209,57272],
       ![46087,48915,48499,62305,63856],
       ![50824,95691,51991,37966,68415],
       ![98744,46330,94409,23037,52769]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 47 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 47 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 47 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 47 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 47 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 47 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 47 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 47 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 47 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 47 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 47 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 47 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 47 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 47 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 47 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 47 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 47 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 47 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 47 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 47 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 47 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 47 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 47 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 47 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 47 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 47 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 47 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 47 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 47 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 47 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 47 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 47 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 47 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 47 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 47 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 47 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 47 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 47 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 47 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 47 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 47 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 47 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 47 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 47 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 47)).det = 0) :
    Has 47 1 r := by
  refine p.certifies 47 1 full tail ?_ r zero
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

end Project095

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
