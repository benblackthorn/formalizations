module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project121

private def p : Plan where
  transform := Matrix.of
    ![![39274,22023,97583,7090,39052,51364,23009,30658],
      ![14839,32982,67599,7340,22726,70127,37621,37738],
      ![95039,45791,74857,59131,41103,47588,74122,94220],
      ![4237,45148,60534,70992,77848,28872,15353,14552],
      ![50496,41316,47404,56919,46974,25110,97521,20486],
      ![50717,96655,6655,2622,19923,17537,72188,86847],
      ![7820,85796,51016,76213,45474,22666,54303,89359],
      ![37552,30253,94307,19666,6873,36709,25847,26104]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![58244,82482,24491,59797,29112],
       ![77533,27734,84278,85575,39117],
       ![50518,71392,57576,35569,55685],
       ![86951,96115,98792,88988,4424],
       ![6514,79365,9791,78064,82044],
       ![75713,97387,46533,78133,6358]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 60 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 60 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 60 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 60 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 60 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 60 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 60 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 60 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 60 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 60 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 60 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 60 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 60 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 60 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 60 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 60 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 60 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 60 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 60 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 60 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 60 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 60 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 60 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 60 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 60 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 60 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 60 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 60 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 60 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 60 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 60 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 60 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 60 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 60 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 60 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 60 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 60 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 60 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 60 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 60 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 60 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 60 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 60 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 60 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 60)).det = 0) :
    Has 60 1 r := by
  refine p.certifies 60 1 full tail ?_ r zero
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

end Project121

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
