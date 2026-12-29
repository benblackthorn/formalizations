module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project147

private def p : Plan where
  transform := Matrix.of
    ![![50861,56339,62487,93462,79997,4073,48716,82362],
      ![94030,20804,37339,53815,61527,78876,5995,73653],
      ![58416,21841,667,21279,75625,45117,2510,12056],
      ![44766,9331,65474,46854,91054,45912,98585,87853],
      ![24412,13122,31288,18666,4271,94746,855,19432],
      ![67999,27051,95904,46784,62507,34728,19922,61130],
      ![97032,14537,96149,39489,57608,95087,27382,45627],
      ![62440,36957,10656,79615,67366,1425,96008,17851]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![69404,9014,9896,40084,44586],
       ![75096,63198,66246,30188,42097],
       ![74966,12780,81065,43365,6383],
       ![72206,76295,99185,97363,79967],
       ![23912,96059,249,28345,44174],
       ![84379,42626,43331,60627,82765]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 73 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 73 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 73 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 73 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 73 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 73 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 73 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 73 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 73 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 73 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 73 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 73 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 73 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 73 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 73 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 73 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 73 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 73 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 73 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 73 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 73 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 73 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 73 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 73 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 73 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 73 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 73 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 73 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 73 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 73 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 73 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 73 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 73 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 73 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 73 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 73 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 73 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 73 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 73 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 73 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 73 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 73 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 73 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 73 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 73)).det = 0) :
    Has 73 1 r := by
  refine p.certifies 73 1 full tail ?_ r zero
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

end Project147

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
