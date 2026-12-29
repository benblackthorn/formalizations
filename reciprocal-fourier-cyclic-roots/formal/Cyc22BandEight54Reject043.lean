module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project043

private def p : Plan where
  transform := Matrix.of
    ![![56830,36689,65583,25726,17577,49418,1171,46980],
      ![88209,59833,29355,13616,2182,20088,50148,36542],
      ![35142,50975,27270,11617,11493,30771,60301,72404],
      ![88738,20394,75200,70026,88276,93686,11483,52152],
      ![98518,21369,54803,10805,8075,49342,35927,21134],
      ![54794,25254,22017,99346,69917,68416,87968,72243],
      ![56487,63366,81793,26030,24903,24689,3473,19232],
      ![21238,22093,43943,42807,77550,63554,49502,79277]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![81621,5216,80930,68343,3638],
       ![90520,98613,12262,22516,58790],
       ![94525,23181,737,65722,67546],
       ![7509,79130,72189,29150,22856],
       ![18979,24498,59715,33388,43165],
       ![32002,72949,95615,63866,97342]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 21 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 21 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 21 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 21 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 21 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 21 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 21 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 21 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 21 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 21 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 21 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 21 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 21 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 21 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 21 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 21 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 21 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 21 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 21 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 21 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 21 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 21 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 21 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 21 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 21 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 21 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 21 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 21 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 21 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 21 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 21 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 21 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 21 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 21 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 21 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 21 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 21 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 21 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 21 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 21 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 21 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 21 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 21 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 21 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 21)).det = 0) :
    Has 21 1 r := by
  refine p.certifies 21 1 full tail ?_ r zero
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

end Project043

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
