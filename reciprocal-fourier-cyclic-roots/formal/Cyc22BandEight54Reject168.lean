module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project168

private def p : Plan where
  transform := Matrix.of
    ![![51656,45788,5439,26406,15317,11885,41598,92724],
      ![13991,24969,15026,97747,27573,15199,65336,65336],
      ![17785,41209,40277,58540,83365,64936,57521,57521],
      ![66555,88016,39249,17289,73727,57967,35527,84392],
      ![76306,66879,55095,88484,34715,40433,57627,6501],
      ![63458,67130,80971,27733,83900,46011,5641,5641],
      ![21413,85956,33638,36408,14054,70734,77695,77695],
      ![88801,80008,30278,47357,67313,92799,59019,10154]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![48834,21319,52418,29666,81113],
       ![48126,60382,42980,53503,23930],
       ![42639,57308,54989,96466,83264],
       ![14579,20193,28311,81026,73945],
       ![20729,77358,72269,84237,44925],
       ![25074,63412,49005,55065,92786]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 102 else
    if x = 47 then 103 else
    if x = 60 then 104 else
    if x = 67 then 105 else
    if x = 102 then 106 else
    if x = 115 then 107 else
    if x = 122 then 108 else
    if x = 149 then 109 else
    if x = 156 then 110 else
    if x = 175 then 111 else 0

private theorem full (x : Fin 11) : p.longOK 84 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 84 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 84 0 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 84 0 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 84 0 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 84 0 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 84 0 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 84 0 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 84 0 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 84 0 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 84 0 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 84 0 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 84 0 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 84 0 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 84 0 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 84 0 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 84 0 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 84 0 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 84 0 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 84 0 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 84 0 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 84 0 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 84 0 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 84 0 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 84 0 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 84 0 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 84 0 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 84 0 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 84 0 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 84 0 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 84 0 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 84 0 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 84 0 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 84 0 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 84 0 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 84 0 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 84 0 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 84 0 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 84 0 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 84 0 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 84 0 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 84 0 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 84 0 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 84 0 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 84)).det = 0) :
    Has 84 0 r := by
  refine p.certifies 84 0 full tail ?_ r zero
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

end Project168

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
