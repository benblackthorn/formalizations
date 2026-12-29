module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project012

private def p : Plan where
  transform := Matrix.of
    ![![36639,37371,22907,1439,51631,72931,67607,9449],
      ![39690,5977,98645,76323,79338,25996,32163,41832],
      ![8110,84643,17382,94940,94898,82523,44733,72726],
      ![65548,71991,61048,27280,74106,68528,55479,75975],
      ![65552,97349,14542,72091,444,77595,3469,68922],
      ![13342,43415,27102,45639,70484,1441,19094,79456],
      ![22256,28351,13948,18885,16551,5713,61779,32499],
      ![48837,30867,44399,63367,12512,65237,15649,19105]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![59797,18374,38271,30635,52906],
       ![6409,18708,22944,78621,73301],
       ![24159,95914,9233,40294,30383],
       ![37537,2504,19647,23226,17078],
       ![7684,34079,79818,92465,85928],
       ![88595,12457,42043,43633,13255]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 192 else 0

private theorem full (x : Fin 11) : p.longOK 6 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 6 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 6 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 6 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 6 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 6 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 6 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 6 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 6 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 6 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 6 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 6 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 6 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 6 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 6 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 6 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 6 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 6 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 6 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 6 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 6 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 6 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 6 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 6 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 6 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 6 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 6 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 6 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 6 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 6 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 6 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 6 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 6 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 6 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 6 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 6 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 6 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 6 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 6 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 6 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 6 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 6 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 6 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 6 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 6)).det = 0) :
    Has 6 0 r := by
  refine p.certifies 6 0 full tail ?_ r zero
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

end Project012

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
