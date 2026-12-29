module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project109

private def p : Plan where
  transform := Matrix.of
    ![![19560,19654,77330,41331,43846,90982,52932,31837],
      ![89465,19522,83830,77084,74404,75984,73588,25344],
      ![39380,14906,96326,27466,28562,38689,16967,92150],
      ![14800,49624,52864,58764,91487,55507,88909,9618],
      ![83394,48084,93518,65201,26668,16178,94769,5380],
      ![30239,2958,2116,61749,66931,47796,10328,92686],
      ![7694,30452,3566,65478,4493,27284,22911,90984],
      ![15442,14782,90405,2891,63573,47544,39560,51965]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![79497,34274,911,71103,81515],
       ![21499,70782,38839,37885,59077],
       ![46973,6754,76709,17806,56344],
       ![52494,83156,90372,5373,28048],
       ![42295,88923,97068,1694,83118],
       ![57214,16083,96064,66120,91861]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun _ => 0

private theorem full (x : Fin 11) : p.longOK 54 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 54 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 54 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 54 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 54 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 54 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 54 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 54 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 54 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 54 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 54 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 54 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 54 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 54 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 54 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 54 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 54 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 54 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 54 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 54 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 54 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 54 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 54 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 54 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 54 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 54 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 54 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 54 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 54 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 54 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 54 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 54 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 54 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 54 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 54 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 54 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 54 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 54 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 54 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 54 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 54 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 54 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 54 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 54 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 54)).det = 0) :
    Has 54 1 r := by
  refine p.certifies 54 1 full tail ?_ r zero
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

end Project109

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
