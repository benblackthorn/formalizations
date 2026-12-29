module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project020

private def p : Plan where
  transform := Matrix.of
    ![![74810,25769,1458,15377,16176,97320,68497,567],
      ![95365,36851,70984,45319,53299,45397,30154,22595],
      ![41884,31326,62316,67466,61798,20298,20747,94129],
      ![37919,6045,65224,71820,68709,86963,80584,82691],
      ![82091,66866,3501,39058,42603,45442,34775,85628],
      ![10503,64204,83084,46890,98547,49387,53210,94130],
      ![1594,95651,18551,99452,38784,36184,49296,60452],
      ![55799,73252,94846,14582,20048,18973,62701,59763]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![85898,66986,66519,93817,22020],
       ![56566,91691,88962,31633,94797],
       ![93923,49131,38950,14681,1119],
       ![85503,18621,69292,88487,50140],
       ![60597,24504,6790,47014,6568],
       ![40458,32525,45497,93496,3291]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 196 else 0

private theorem full (x : Fin 11) : p.longOK 10 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 10 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 10 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 10 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 10 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 10 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 10 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 10 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 10 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 10 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 10 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 10 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 10 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 10 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 10 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 10 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 10 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 10 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 10 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 10 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 10 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 10 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 10 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 10 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 10 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 10 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 10 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 10 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 10 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 10 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 10 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 10 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 10 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 10 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 10 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 10 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 10 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 10 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 10 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 10 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 10 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 10 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 10 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 10 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 10)).det = 0) :
    Has 10 0 r := by
  refine p.certifies 10 0 full tail ?_ r zero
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

end Project020

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
