module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project098

private def p : Plan where
  transform := Matrix.of
    ![![46107,65933,59437,12413,37761,95474,63360,10098],
      ![1485,4655,31977,78468,81411,3745,97104,80224],
      ![16112,28600,75719,19793,22893,12251,81669,81723],
      ![86283,803,32849,89308,57917,38517,57840,27937],
      ![32932,60883,49799,66230,76678,59893,36437,72212],
      ![66725,15896,70135,26239,52886,35944,20069,26012],
      ![84344,1860,13618,27806,10407,81422,67228,63467],
      ![65977,21352,66430,79707,60011,72718,76248,38291]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![27383,47468,79534,27251,80665],
       ![22897,38906,53713,38803,62016],
       ![70914,9932,71577,71184,13043],
       ![98844,79390,18857,7136,58924],
       ![39583,96561,92830,26614,87307],
       ![40351,27715,83452,28993,98008]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 235 else 0

private theorem full (x : Fin 11) : p.longOK 49 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 49 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 49 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 49 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 49 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 49 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 49 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 49 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 49 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 49 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 49 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 49 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 49 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 49 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 49 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 49 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 49 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 49 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 49 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 49 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 49 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 49 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 49 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 49 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 49 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 49 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 49 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 49 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 49 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 49 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 49 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 49 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 49 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 49 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 49 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 49 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 49 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 49 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 49 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 49 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 49 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 49 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 49 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 49 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 49)).det = 0) :
    Has 49 0 r := by
  refine p.certifies 49 0 full tail ?_ r zero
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

end Project098

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
