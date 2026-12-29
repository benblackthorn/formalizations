module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project155

private def p : Plan where
  transform := Matrix.of
    ![![79381,32158,83360,57560,18552,89058,76655,5307],
      ![1349,32819,99209,64939,30840,66217,20170,42778],
      ![5744,82285,3884,78103,27329,57989,72418,66938],
      ![96723,10108,87687,39676,23696,34056,20198,3654],
      ![49875,30071,99949,40398,59670,47679,34320,97972],
      ![52432,1826,22642,50868,75822,7978,59864,35757],
      ![38582,36787,69488,42214,89179,75831,88011,12417],
      ![75879,73919,33736,26206,74876,21156,28328,35150]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![44668,14382,17253,57880,47243],
       ![83579,53748,7603,49846,36016],
       ![5321,74914,28801,15614,47390],
       ![20460,55537,72083,43772,12440],
       ![97402,55591,39777,26951,84868],
       ![97212,76608,34002,50332,28448]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 77 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 77 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 77 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 77 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 77 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 77 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 77 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 77 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 77 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 77 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 77 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 77 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 77 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 77 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 77 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 77 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 77 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 77 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 77 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 77 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 77 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 77 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 77 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 77 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 77 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 77 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 77 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 77 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 77 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 77 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 77 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 77 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 77 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 77 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 77 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 77 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 77 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 77 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 77 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 77 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 77 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 77 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 77 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 77 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 77)).det = 0) :
    Has 77 1 r := by
  refine p.certifies 77 1 full tail ?_ r zero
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

end Project155

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
