module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project073

private def p : Plan where
  transform := Matrix.of
    ![![63567,71142,81605,18846,49947,21650,43805,19670],
      ![51074,35189,39701,47855,53674,77987,83370,66136],
      ![92748,41433,36594,71453,62748,28743,93272,82970],
      ![18523,77110,15299,3097,87496,44285,18326,38923],
      ![75219,13819,81984,71048,6448,46897,38397,63232],
      ![85472,76273,85783,35239,85166,58079,31921,77951],
      ![43156,73698,27961,30187,4741,18536,49919,11297],
      ![70197,11300,31037,22248,49744,3796,40954,39785]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![88785,33765,53153,65166,96993],
       ![74600,77333,56692,68748,89526],
       ![57665,56248,72796,25121,38287],
       ![14493,44997,72937,22093,17465],
       ![11924,2807,61947,36271,15503],
       ![79986,36849,84343,64173,13135]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 36 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 36 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 36 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 36 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 36 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 36 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 36 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 36 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 36 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 36 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 36 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 36 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 36 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 36 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 36 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 36 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 36 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 36 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 36 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 36 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 36 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 36 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 36 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 36 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 36 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 36 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 36 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 36 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 36 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 36 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 36 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 36 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 36 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 36 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 36 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 36 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 36 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 36 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 36 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 36 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 36 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 36 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 36 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 36 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 36)).det = 0) :
    Has 36 1 r := by
  refine p.certifies 36 1 full tail ?_ r zero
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

end Project073

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
