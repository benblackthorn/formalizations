module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project181

private def p : Plan where
  transform := Matrix.of
    ![![58352,47135,29707,55986,4967,43390,40285,10112],
      ![17945,26824,96653,81782,79611,61381,99121,93568],
      ![58075,36971,27232,89968,9708,43946,14006,9051],
      ![24079,21041,85371,92703,44694,70855,89056,87283],
      ![65818,21205,87422,58493,84265,24088,4615,69116],
      ![83308,3418,21886,50902,44346,3635,54249,57460],
      ![85814,84588,14932,89711,42346,27820,42657,77897],
      ![6574,58791,36761,80401,90027,24858,55975,95468]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![84731,51507,83189,41309,22491],
       ![84972,56378,66081,16086,57459],
       ![65956,72569,33039,84236,57551],
       ![31015,81620,91825,69953,39420],
       ![60811,48064,30422,88356,88324],
       ![72478,89825,95407,32,34727]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 124 then 282 else
    if x = 224 then 283 else 0

private theorem full (x : Fin 11) : p.longOK 90 x := by
  unfold Plan.longOK
  fin_cases x <;> decide +kernel

private theorem tail (i : Fin 3) : p.shortOK 90 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide +kernel

private theorem b00 : p.blockOK 90 1 0 := by unfold Plan.blockOK; decide +kernel
private theorem b01 : p.blockOK 90 1 1 := by unfold Plan.blockOK; decide +kernel
private theorem b02 : p.blockOK 90 1 2 := by unfold Plan.blockOK; decide +kernel
private theorem b03 : p.blockOK 90 1 3 := by unfold Plan.blockOK; decide +kernel
private theorem b04 : p.blockOK 90 1 4 := by unfold Plan.blockOK; decide +kernel
private theorem b05 : p.blockOK 90 1 5 := by unfold Plan.blockOK; decide +kernel
private theorem b06 : p.blockOK 90 1 6 := by unfold Plan.blockOK; decide +kernel
private theorem b07 : p.blockOK 90 1 7 := by unfold Plan.blockOK; decide +kernel
private theorem b08 : p.blockOK 90 1 8 := by unfold Plan.blockOK; decide +kernel
private theorem b09 : p.blockOK 90 1 9 := by unfold Plan.blockOK; decide +kernel
private theorem b10 : p.blockOK 90 1 10 := by unfold Plan.blockOK; decide +kernel
private theorem b11 : p.blockOK 90 1 11 := by unfold Plan.blockOK; decide +kernel
private theorem b12 : p.blockOK 90 1 12 := by unfold Plan.blockOK; decide +kernel
private theorem b13 : p.blockOK 90 1 13 := by unfold Plan.blockOK; decide +kernel
private theorem b14 : p.blockOK 90 1 14 := by unfold Plan.blockOK; decide +kernel
private theorem b15 : p.blockOK 90 1 15 := by unfold Plan.blockOK; decide +kernel
private theorem b16 : p.blockOK 90 1 16 := by unfold Plan.blockOK; decide +kernel
private theorem b17 : p.blockOK 90 1 17 := by unfold Plan.blockOK; decide +kernel
private theorem b18 : p.blockOK 90 1 18 := by unfold Plan.blockOK; decide +kernel
private theorem b19 : p.blockOK 90 1 19 := by unfold Plan.blockOK; decide +kernel
private theorem b20 : p.blockOK 90 1 20 := by unfold Plan.blockOK; decide +kernel
private theorem b21 : p.blockOK 90 1 21 := by unfold Plan.blockOK; decide +kernel
private theorem b22 : p.blockOK 90 1 22 := by unfold Plan.blockOK; decide +kernel
private theorem b23 : p.blockOK 90 1 23 := by unfold Plan.blockOK; decide +kernel
private theorem b24 : p.blockOK 90 1 24 := by unfold Plan.blockOK; decide +kernel
private theorem b25 : p.blockOK 90 1 25 := by unfold Plan.blockOK; decide +kernel
private theorem b26 : p.blockOK 90 1 26 := by unfold Plan.blockOK; decide +kernel
private theorem b27 : p.blockOK 90 1 27 := by unfold Plan.blockOK; decide +kernel
private theorem b28 : p.blockOK 90 1 28 := by unfold Plan.blockOK; decide +kernel
private theorem b29 : p.blockOK 90 1 29 := by unfold Plan.blockOK; decide +kernel
private theorem b30 : p.blockOK 90 1 30 := by unfold Plan.blockOK; decide +kernel
private theorem b31 : p.blockOK 90 1 31 := by unfold Plan.blockOK; decide +kernel
private theorem b32 : p.blockOK 90 1 32 := by unfold Plan.blockOK; decide +kernel
private theorem b33 : p.blockOK 90 1 33 := by unfold Plan.blockOK; decide +kernel
private theorem b34 : p.blockOK 90 1 34 := by unfold Plan.blockOK; decide +kernel
private theorem b35 : p.blockOK 90 1 35 := by unfold Plan.blockOK; decide +kernel
private theorem b36 : p.blockOK 90 1 36 := by unfold Plan.blockOK; decide +kernel
private theorem b37 : p.blockOK 90 1 37 := by unfold Plan.blockOK; decide +kernel
private theorem b38 : p.blockOK 90 1 38 := by unfold Plan.blockOK; decide +kernel
private theorem b39 : p.blockOK 90 1 39 := by unfold Plan.blockOK; decide +kernel
private theorem b40 : p.blockOK 90 1 40 := by unfold Plan.blockOK; decide +kernel
private theorem b41 : p.blockOK 90 1 41 := by unfold Plan.blockOK; decide +kernel

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 90)).det = 0) :
    Has 90 1 r := by
  refine p.certifies 90 1 full tail ?_ r zero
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

end Project181

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
