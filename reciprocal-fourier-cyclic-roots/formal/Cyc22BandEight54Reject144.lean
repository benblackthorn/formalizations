module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project144

private def p : Plan where
  transform := Matrix.of
    ![![83221,39853,89324,67667,19174,97208,91038,91038],
      ![53454,11199,1077,22526,2982,12947,3176,93939],
      ![84164,46570,99207,76795,60010,23717,92262,1499],
      ![29139,2369,10374,32994,17825,16115,13506,13506],
      ![56299,65184,64509,71201,45369,31483,86833,96061],
      ![56479,26609,41427,50271,85605,14176,81462,81462],
      ![99066,96867,87272,74168,32941,91708,19199,19199],
      ![38134,11322,6774,4342,36067,12619,12488,3260]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![26587,73404,7739,57187,50038],
       ![91882,65326,44929,3590,26956],
       ![65770,71195,44154,35540,26956],
       ![87817,39619,51402,75274,26640],
       ![97276,28866,76188,90602,62211],
       ![30631,21562,75560,37779,7180]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 52 else
    if x = 47 then 53 else
    if x = 60 then 54 else
    if x = 67 then 55 else
    if x = 102 then 56 else
    if x = 115 then 57 else
    if x = 122 then 58 else
    if x = 149 then 59 else
    if x = 156 then 60 else
    if x = 175 then 61 else 0

private theorem full (x : Fin 11) : p.longOK 72 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 72 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 72 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 72 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 72 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 72 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 72 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 72 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 72 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 72 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 72 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 72 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 72 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 72 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 72 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 72 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 72 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 72 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 72 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 72 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 72 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 72 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 72 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 72 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 72 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 72 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 72 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 72 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 72 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 72 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 72 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 72 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 72 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 72 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 72 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 72 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 72 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 72 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 72 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 72 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 72 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 72 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 72 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 72 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 72)).det = 0) :
    Has 72 0 r := by
  refine p.certifies 72 0 full tail ?_ r zero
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

end Project144

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
