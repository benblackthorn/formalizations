module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project074

private def p : Plan where
  transform := Matrix.of
    ![![76351,62488,41137,98707,17256,96603,30297,69048],
      ![73860,83015,4296,10705,84955,4644,97758,54438],
      ![50913,27620,80735,85806,67723,26416,51238,35161],
      ![48854,26859,73814,4764,30048,22324,20689,41335],
      ![67557,96507,62605,57358,84542,81789,48134,38663],
      ![33613,22560,56229,18299,56710,49656,65361,72394],
      ![81381,56406,67122,16991,53829,73459,67151,35128],
      ![67427,24509,14026,7343,4901,45073,19336,53797]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![45249,46382,96497,35007,70708],
       ![55364,22982,95584,84891,44560],
       ![27670,57126,31918,98078,11596],
       ![12268,33131,19455,58751,1265],
       ![30125,42616,8248,55466,36120],
       ![72495,59411,36988,98762,65775]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 223 else 0

private theorem full (x : Fin 11) : p.longOK 37 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 37 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 37 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 37 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 37 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 37 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 37 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 37 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 37 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 37 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 37 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 37 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 37 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 37 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 37 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 37 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 37 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 37 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 37 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 37 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 37 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 37 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 37 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 37 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 37 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 37 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 37 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 37 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 37 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 37 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 37 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 37 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 37 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 37 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 37 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 37 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 37 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 37 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 37 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 37 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 37 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 37 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 37 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 37 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 37)).det = 0) :
    Has 37 0 r := by
  refine p.certifies 37 0 full tail ?_ r zero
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

end Project074

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
