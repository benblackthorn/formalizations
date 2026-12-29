module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project141

private def p : Plan where
  transform := Matrix.of
    ![![10088,59996,30696,52132,70193,32291,5031,3071],
      ![84506,87402,88680,41829,1672,81727,70939,40883],
      ![67531,9019,14774,28232,9496,39400,99736,79508],
      ![34812,82583,11067,98478,61443,95997,87063,31620],
      ![15882,85024,46850,26064,56765,25811,4161,63650],
      ![89804,214,63849,2687,85436,90066,2473,47381],
      ![73098,35151,73892,68795,11207,93988,33644,73762],
      ![24244,40575,70156,81747,3761,40675,96917,60089]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![61116,22006,43761,26555,13763],
       ![51563,43737,65193,40012,27711],
       ![67731,98042,49404,88796,96414],
       ![63365,44753,85283,53999,34682],
       ![20914,44587,65934,48312,44766],
       ![35283,46847,90388,42298,82636]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 399 then 258 else 0

private theorem full (x : Fin 11) : p.longOK 70 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 70 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 70 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 70 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 70 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 70 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 70 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 70 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 70 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 70 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 70 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 70 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 70 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 70 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 70 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 70 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 70 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 70 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 70 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 70 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 70 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 70 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 70 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 70 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 70 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 70 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 70 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 70 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 70 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 70 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 70 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 70 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 70 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 70 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 70 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 70 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 70 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 70 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 70 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 70 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 70 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 70 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 70 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 70 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 70)).det = 0) :
    Has 70 1 r := by
  refine p.certifies 70 1 full tail ?_ r zero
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

end Project141

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
