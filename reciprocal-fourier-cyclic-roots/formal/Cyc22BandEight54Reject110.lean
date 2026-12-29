module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project110

private def p : Plan where
  transform := Matrix.of
    ![![20210,7297,59398,27609,79492,93647,18010,49276],
      ![81036,41985,41741,5805,69132,76241,8602,60778],
      ![60934,79644,30851,67297,10498,33223,81552,55912],
      ![87798,71056,67992,99271,40860,46867,91818,34016],
      ![62316,26604,80249,66747,12433,45099,11897,95313],
      ![72923,75055,9396,22931,26269,79942,13810,82997],
      ![48825,28629,59818,8218,98635,39330,8953,84135],
      ![65914,69694,50519,2095,62645,85606,65331,37528]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![20904,88238,72134,88707,97977],
       ![23478,26378,64100,23526,50404],
       ![21488,4077,19102,2327,89766],
       ![11087,59896,69929,70505,58052],
       ![71003,38305,10362,32553,11995],
       ![52021,83078,64345,82354,91769]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 241 else 0

private theorem full (x : Fin 11) : p.longOK 55 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 55 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 55 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 55 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 55 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 55 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 55 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 55 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 55 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 55 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 55 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 55 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 55 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 55 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 55 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 55 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 55 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 55 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 55 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 55 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 55 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 55 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 55 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 55 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 55 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 55 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 55 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 55 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 55 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 55 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 55 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 55 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 55 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 55 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 55 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 55 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 55 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 55 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 55 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 55 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 55 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 55 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 55 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 55 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 55)).det = 0) :
    Has 55 0 r := by
  refine p.certifies 55 0 full tail ?_ r zero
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

end Project110

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
