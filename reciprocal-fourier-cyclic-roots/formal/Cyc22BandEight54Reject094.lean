module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project094

private def p : Plan where
  transform := Matrix.of
    ![![19808,43066,45117,73220,18664,95468,69303,48501],
      ![69104,79856,84733,66998,84388,66610,97434,23238],
      ![43015,86317,54211,58875,4008,31584,25578,43468],
      ![18060,90734,15921,889,92922,56316,7667,84775],
      ![73592,81187,44206,69819,1108,62447,65089,54390],
      ![34552,63659,82862,58433,33004,16762,20886,20833],
      ![92836,47056,77056,75646,83088,52084,31856,53554],
      ![48998,8080,95849,96075,82782,18693,82151,71205]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![79431,43101,94785,57137,86918],
       ![11990,13167,71094,5489,52754],
       ![54769,95803,7425,76928,17051],
       ![57271,63337,50867,2609,85826],
       ![25833,24609,91903,1989,74557],
       ![70678,59955,83889,55829,82857]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 233 else 0

private theorem full (x : Fin 11) : p.longOK 47 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 47 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 47 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 47 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 47 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 47 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 47 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 47 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 47 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 47 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 47 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 47 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 47 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 47 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 47 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 47 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 47 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 47 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 47 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 47 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 47 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 47 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 47 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 47 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 47 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 47 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 47 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 47 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 47 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 47 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 47 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 47 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 47 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 47 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 47 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 47 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 47 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 47 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 47 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 47 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 47 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 47 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 47 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 47 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 47)).det = 0) :
    Has 47 0 r := by
  refine p.certifies 47 0 full tail ?_ r zero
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

end Project094

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
