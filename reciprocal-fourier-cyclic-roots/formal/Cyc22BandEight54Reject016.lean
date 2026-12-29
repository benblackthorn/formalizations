module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project016

private def p : Plan where
  transform := Matrix.of
    ![![3299,60342,7882,81875,96580,15957,18373,15666],
      ![63042,62271,84437,30280,59943,10307,38566,51118],
      ![88037,45942,16296,6064,43643,72479,50099,77404],
      ![95600,31427,91367,81763,99807,51244,92944,55794],
      ![28817,83391,79842,95923,61996,49036,89891,11059],
      ![18371,74346,73212,79675,54369,2149,5580,92262],
      ![55816,19646,37757,24367,62396,26782,11347,61862],
      ![46983,22599,9171,17,21221,72019,93164,34799]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![90636,43756,37415,75179,52988],
       ![46598,27134,91493,67018,67731],
       ![75231,19136,30215,45961,29440],
       ![40386,97054,34282,188,28073],
       ![16482,2054,83997,53764,43686],
       ![83942,92045,87615,13820,22552]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 194 else 0

private theorem full (x : Fin 11) : p.longOK 8 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 8 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 8 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 8 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 8 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 8 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 8 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 8 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 8 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 8 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 8 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 8 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 8 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 8 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 8 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 8 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 8 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 8 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 8 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 8 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 8 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 8 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 8 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 8 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 8 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 8 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 8 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 8 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 8 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 8 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 8 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 8 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 8 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 8 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 8 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 8 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 8 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 8 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 8 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 8 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 8 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 8 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 8 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 8 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 8)).det = 0) :
    Has 8 0 r := by
  refine p.certifies 8 0 full tail ?_ r zero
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

end Project016

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
