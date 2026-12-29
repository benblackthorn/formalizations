module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project008

private def p : Plan where
  transform := Matrix.of
    ![![13917,1550,21646,74565,38309,76971,71467,1549],
      ![79765,28880,87929,45528,57871,39315,46182,14494],
      ![20892,14990,71719,22167,70214,76896,95589,27497],
      ![35413,54571,18688,57722,33588,56796,86735,56451],
      ![62196,82677,77109,59657,68330,26976,2001,21018],
      ![21354,71474,63354,30552,13248,1464,3086,95441],
      ![60950,72079,84244,48158,34542,73451,50613,75918],
      ![5487,73743,75266,61615,83862,48095,44291,7605]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![74629,82912,16119,68853,57461],
       ![43711,67343,24526,91914,72480],
       ![4205,53586,92808,46362,3022],
       ![40692,67343,47015,65832,79092],
       ![17080,51775,27546,3590,1],
       ![56979,3591,78362,99989,61053]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 188 else
    if x = 64 then 189 else
    if x = 178 then 190 else 0

private theorem full (x : Fin 11) : p.longOK 4 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 4 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 4 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 4 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 4 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 4 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 4 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 4 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 4 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 4 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 4 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 4 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 4 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 4 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 4 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 4 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 4 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 4 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 4 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 4 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 4 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 4 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 4 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 4 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 4 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 4 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 4 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 4 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 4 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 4 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 4 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 4 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 4 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 4 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 4 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 4 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 4 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 4 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 4 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 4 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 4 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 4 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 4 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 4 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 4)).det = 0) :
    Has 4 0 r := by
  refine p.certifies 4 0 full tail ?_ r zero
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

end Project008

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
