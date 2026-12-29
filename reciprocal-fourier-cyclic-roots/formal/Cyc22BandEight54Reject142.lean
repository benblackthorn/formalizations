module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project142

private def p : Plan where
  transform := Matrix.of
    ![![10341,61993,15644,26919,7558,47750,10112,10112],
      ![9389,99623,79891,28568,51459,55393,47927,38699],
      ![5241,50028,85688,36057,99825,89370,54660,63888],
      ![25025,88329,18759,8447,41140,57465,87283,87283],
      ![12951,68704,51406,28657,14040,4300,51877,61105],
      ![66169,10730,63145,5843,10027,50461,77901,77901],
      ![66592,60753,53688,26927,43895,69719,6162,6162],
      ![4275,59795,31743,38564,32029,25506,64042,54814]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![39212,37129,85573,92218,21869],
       ![12288,10795,16438,28137,88294],
       ![65864,60221,73077,38350,95538],
       ![68854,58649,18279,80520,39180],
       ![68823,70907,61642,53565,92808],
       ![44931,62271,44963,7182,62274]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 27 then 42 else
    if x = 47 then 43 else
    if x = 60 then 44 else
    if x = 67 then 45 else
    if x = 102 then 46 else
    if x = 115 then 47 else
    if x = 122 then 48 else
    if x = 149 then 49 else
    if x = 156 then 50 else
    if x = 175 then 51 else 0

private theorem full (x : Fin 11) : p.longOK 71 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 71 0 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 71 0 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 71 0 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 71 0 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 71 0 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 71 0 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 71 0 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 71 0 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 71 0 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 71 0 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 71 0 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 71 0 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 71 0 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 71 0 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 71 0 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 71 0 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 71 0 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 71 0 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 71 0 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 71 0 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 71 0 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 71 0 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 71 0 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 71 0 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 71 0 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 71 0 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 71 0 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 71 0 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 71 0 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 71 0 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 71 0 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 71 0 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 71 0 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 71 0 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 71 0 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 71 0 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 71 0 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 71 0 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 71 0 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 71 0 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 71 0 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 71 0 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 71 0 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 0 r) (columns 71)).det = 0) :
    Has 71 0 r := by
  refine p.certifies 71 0 full tail ?_ r zero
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

end Project142

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
