module

public import Cyc22BandEight54Plan

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators

noncomputable section

local notation "R₉" => ZMod 99991

namespace Project129

private def p : Plan where
  transform := Matrix.of
    ![![79910,32183,77393,53734,28370,27071,49854,79261],
      ![34997,9901,70140,69197,31090,72601,19191,87885],
      ![52961,89585,10725,55966,38045,46736,50182,82002],
      ![69540,40949,37008,52509,55363,43227,18744,28346],
      ![69634,29341,85781,98258,86361,17548,23288,4003],
      ![805,74582,29435,87926,15089,82273,35019,34509],
      ![88199,47953,43879,34847,54807,83673,39295,99233],
      ![3919,75470,45603,47518,90839,26835,64400,84716]]
  projected := fun x =>
    (![![1,0,0,0,0],
       ![0,1,0,0,0],
       ![0,0,1,0,0],
       ![0,0,0,1,0],
       ![0,0,0,0,1],
       ![48160,70437,92984,15270,51596],
       ![93700,63925,40265,79377,19344],
       ![58244,96005,55109,955,3404],
       ![72852,46790,79578,41849,27701],
       ![78768,24399,90862,8947,53133],
       ![48239,98407,41165,53583,44803]] : Fin 11 → Fin 5 → R₉) ⟨x.val,x.val_lt⟩
  lookup := fun x =>
    if x = 144 then 252 else 0

private theorem full (x : Fin 11) : p.longOK 64 x := by
  unfold Plan.longOK
  fin_cases x <;> decide

private theorem tail (i : Fin 3) : p.shortOK 64 1 i := by
  unfold Plan.shortOK
  fin_cases i <;> decide

private theorem b00 : p.blockOK 64 1 0 := by unfold Plan.blockOK; decide
private theorem b01 : p.blockOK 64 1 1 := by unfold Plan.blockOK; decide
private theorem b02 : p.blockOK 64 1 2 := by unfold Plan.blockOK; decide
private theorem b03 : p.blockOK 64 1 3 := by unfold Plan.blockOK; decide
private theorem b04 : p.blockOK 64 1 4 := by unfold Plan.blockOK; decide
private theorem b05 : p.blockOK 64 1 5 := by unfold Plan.blockOK; decide
private theorem b06 : p.blockOK 64 1 6 := by unfold Plan.blockOK; decide
private theorem b07 : p.blockOK 64 1 7 := by unfold Plan.blockOK; decide
private theorem b08 : p.blockOK 64 1 8 := by unfold Plan.blockOK; decide
private theorem b09 : p.blockOK 64 1 9 := by unfold Plan.blockOK; decide
private theorem b10 : p.blockOK 64 1 10 := by unfold Plan.blockOK; decide
private theorem b11 : p.blockOK 64 1 11 := by unfold Plan.blockOK; decide
private theorem b12 : p.blockOK 64 1 12 := by unfold Plan.blockOK; decide
private theorem b13 : p.blockOK 64 1 13 := by unfold Plan.blockOK; decide
private theorem b14 : p.blockOK 64 1 14 := by unfold Plan.blockOK; decide
private theorem b15 : p.blockOK 64 1 15 := by unfold Plan.blockOK; decide
private theorem b16 : p.blockOK 64 1 16 := by unfold Plan.blockOK; decide
private theorem b17 : p.blockOK 64 1 17 := by unfold Plan.blockOK; decide
private theorem b18 : p.blockOK 64 1 18 := by unfold Plan.blockOK; decide
private theorem b19 : p.blockOK 64 1 19 := by unfold Plan.blockOK; decide
private theorem b20 : p.blockOK 64 1 20 := by unfold Plan.blockOK; decide
private theorem b21 : p.blockOK 64 1 21 := by unfold Plan.blockOK; decide
private theorem b22 : p.blockOK 64 1 22 := by unfold Plan.blockOK; decide
private theorem b23 : p.blockOK 64 1 23 := by unfold Plan.blockOK; decide
private theorem b24 : p.blockOK 64 1 24 := by unfold Plan.blockOK; decide
private theorem b25 : p.blockOK 64 1 25 := by unfold Plan.blockOK; decide
private theorem b26 : p.blockOK 64 1 26 := by unfold Plan.blockOK; decide
private theorem b27 : p.blockOK 64 1 27 := by unfold Plan.blockOK; decide
private theorem b28 : p.blockOK 64 1 28 := by unfold Plan.blockOK; decide
private theorem b29 : p.blockOK 64 1 29 := by unfold Plan.blockOK; decide
private theorem b30 : p.blockOK 64 1 30 := by unfold Plan.blockOK; decide
private theorem b31 : p.blockOK 64 1 31 := by unfold Plan.blockOK; decide
private theorem b32 : p.blockOK 64 1 32 := by unfold Plan.blockOK; decide
private theorem b33 : p.blockOK 64 1 33 := by unfold Plan.blockOK; decide
private theorem b34 : p.blockOK 64 1 34 := by unfold Plan.blockOK; decide
private theorem b35 : p.blockOK 64 1 35 := by unfold Plan.blockOK; decide
private theorem b36 : p.blockOK 64 1 36 := by unfold Plan.blockOK; decide
private theorem b37 : p.blockOK 64 1 37 := by unfold Plan.blockOK; decide
private theorem b38 : p.blockOK 64 1 38 := by unfold Plan.blockOK; decide
private theorem b39 : p.blockOK 64 1 39 := by unfold Plan.blockOK; decide
private theorem b40 : p.blockOK 64 1 40 := by unfold Plan.blockOK; decide
private theorem b41 : p.blockOK 64 1 41 := by unfold Plan.blockOK; decide

theorem closed (r : Fin 462)
    (zero : (bank (88737 : R₉) (rows 1 r) (columns 64)).det = 0) :
    Has 64 1 r := by
  refine p.certifies 64 1 full tail ?_ r zero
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

end Project129

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
