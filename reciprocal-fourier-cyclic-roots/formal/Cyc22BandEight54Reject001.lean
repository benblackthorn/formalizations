module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project001

private def p : Plan where
  transform := Matrix.of
    ![![87644,40374,46735,43809,31416,13374,67241,69372],
      ![25029,13173,90982,82702,88087,10918,44232,44841],
      ![23346,97764,52684,66657,59522,47672,63249,89061],
      ![49512,98703,89956,49091,12711,74691,29433,95858],
      ![92865,41981,85239,52374,77510,72892,61463,15631],
      ![85000,42155,96591,28354,47873,93205,5960,826],
      ![79479,56324,34396,12381,17402,15403,65429,19159],
      ![57081,9490,3372,64596,65443,71809,62957,65216]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![10413,82812,68917,50159,87673],
       ![59668,51036,35229,32481,21569],
       ![35600,81471,16156,58218,8538],
       ![22660,29277,78658,62450,6938],
       ![59484,15315,59477,62645,3062],
       ![97926,46047,93375,92122,70495]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 0 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 0 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 0 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 0 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 0 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 0 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 0 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 0 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 0 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 0 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 0 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 0 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 0 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 0 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 0 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 0 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 0 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 0 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 0 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 0 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 0 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 0 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 0 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 0 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 0 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 0 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 0 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 0 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 0 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 0 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 0 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 0 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 0 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 0 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 0 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 0 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 0 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 0 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 0 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 0 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 0 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 0 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 0 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 0 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 0)).det = 0) :
    Has 0 1 r := by
  refine p.certifies 0 1 full tail ?_ r zero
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

end Project001

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
