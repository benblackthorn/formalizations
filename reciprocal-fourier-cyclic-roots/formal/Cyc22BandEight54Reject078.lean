module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project078

private def p : Plan where
  transform := Matrix.of
    ![![84377,99575,63877,54686,74235,69372,16878,7061],
      ![23618,46795,81850,95543,68330,25309,14619,68732],
      ![16962,18368,85887,94929,50916,74167,61891,40709],
      ![25030,35244,68359,54815,6501,81130,6603,83480],
      ![25882,32697,98126,73888,49538,75887,39687,90321],
      ![20177,31104,48885,97013,61029,26988,98920,4060],
      ![25124,12543,6165,32850,71272,97292,51171,89745],
      ![78804,23647,46806,96222,18143,49810,10204,15856]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![80046,12947,16799,96017,4854],
       ![45408,46782,71990,18602,52089],
       ![9827,74421,34601,98042,99016],
       ![95523,97094,87553,85245,57975],
       ![33078,41550,32200,79426,15521],
       ![36090,27178,56829,22631,70517]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 225 else 0

private theorem full (x : Fin 11) : p.longOK 39 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 39 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 39 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 39 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 39 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 39 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 39 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 39 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 39 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 39 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 39 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 39 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 39 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 39 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 39 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 39 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 39 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 39 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 39 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 39 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 39 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 39 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 39 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 39 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 39 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 39 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 39 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 39 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 39 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 39 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 39 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 39 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 39 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 39 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 39 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 39 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 39 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 39 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 39 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 39 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 39 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 39 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 39 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 39 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 39)).det = 0) :
    Has 39 0 r := by
  refine p.certifies 39 0 full tail ?_ r zero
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

end Project078

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
