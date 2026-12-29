module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project085

private def p : Plan where
  transform := Matrix.of
    ![![19896,1991,52015,74375,99985,46790,16362,25984],
      ![23228,2476,49112,35758,95303,28486,31901,18973],
      ![99405,5312,39261,12570,75390,19303,16826,96437],
      ![75312,11080,64826,72775,40383,17739,9889,52627],
      ![2667,34629,39127,91710,25149,33344,22356,78254],
      ![51899,51133,74842,21774,73156,34296,4222,63218],
      ![86564,67604,56414,50244,62796,14841,68730,67661],
      ![40994,25757,24367,40758,27793,5183,29696,96801]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![82566,39028,95744,10361,43452],
       ![50348,47158,91482,52701,92825],
       ![60792,62009,34633,27094,48371],
       ![71024,77379,5088,77756,18808],
       ![2317,41069,23971,46391,88789],
       ![32925,33329,49054,85669,7727]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 42 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 42 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 42 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 42 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 42 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 42 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 42 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 42 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 42 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 42 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 42 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 42 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 42 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 42 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 42 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 42 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 42 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 42 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 42 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 42 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 42 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 42 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 42 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 42 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 42 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 42 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 42 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 42 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 42 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 42 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 42 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 42 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 42 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 42 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 42 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 42 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 42 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 42 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 42 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 42 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 42 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 42 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 42 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 42 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 42)).det = 0) :
    Has 42 1 r := by
  refine p.certifies 42 1 full tail ?_ r zero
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

end Project085

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
