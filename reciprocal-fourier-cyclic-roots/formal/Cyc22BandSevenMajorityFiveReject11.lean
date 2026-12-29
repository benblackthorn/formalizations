module

public import Cyc22BandSevenMajorityFiveCompression

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64.FullSigned (rowSlot rowBlocks detFive)

local notation "L₃" => ZMod 30097

namespace Split11

private def transform : ProjectionMatrix :=
  Matrix.of
   ![![10016,14577,23959,8410,8215,4674,309],
     ![6564,16049,28658,26226,23283,3098,7391],
     ![15012,26848,9762,27911,14616,7587,26368],
     ![3682,17234,14185,22741,21033,19341,29437],
     ![1618,9508,23564,15571,6898,22067,4994],
     ![12331,11550,23923,14864,21144,28199,25516],
     ![10972,24622,26434,4665,25199,5325,26373]]

private def projected : ProjectionRows :=
  fun x => (![![1,0,0,0,0],
            ![0,1,0,0,0],
            ![0,0,1,0,0],
            ![0,0,0,1,0],
            ![0,0,0,0,1],
            ![25695,20897,8617,9584,6552],
            ![9584,26085,11161,6137,9013],
            ![12840,24572,16319,13821,29960],
            ![11345,20342,19195,29010,17899],
            ![23254,9455,18980,12977,19897],
            ![25370,3236,4349,9460,22653]] : Fin 11 → Fin 5 → L₃) ⟨x.val,x.val_lt⟩

private theorem long0 : ∀ j, projectedLong 11 transform 0 j = projected 0 j := by decide
private theorem long1 : ∀ j, projectedLong 11 transform 1 j = projected 1 j := by decide
private theorem long2 : ∀ j, projectedLong 11 transform 2 j = projected 2 j := by decide
private theorem long3 : ∀ j, projectedLong 11 transform 3 j = projected 3 j := by decide
private theorem long4 : ∀ j, projectedLong 11 transform 4 j = projected 4 j := by decide
private theorem long5 : ∀ j, projectedLong 11 transform 5 j = projected 5 j := by decide
private theorem long6 : ∀ j, projectedLong 11 transform 6 j = projected 6 j := by decide
private theorem long7 : ∀ j, projectedLong 11 transform 7 j = projected 7 j := by decide
private theorem long8 : ∀ j, projectedLong 11 transform 8 j = projected 8 j := by decide
private theorem long9 : ∀ j, projectedLong 11 transform 9 j = projected 9 j := by decide
private theorem long10 : ∀ j, projectedLong 11 transform 10 j = projected 10 j := by decide

private theorem long : ∀ x j, projectedLong 11 transform x j = projected x j := by
  intro x
  have all (i : Fin 11) : ∀ j,
      projectedLong 11 transform (i.val : F₁₁) j = projected (i.val : F₁₁) j := by
    fin_cases i
    · exact long0
    · exact long1
    · exact long2
    · exact long3
    · exact long4
    · exact long5
    · exact long6
    · exact long7
    · exact long8
    · exact long9
    · exact long10
  simpa only [ZMod.natCast_zmod_val] using all ⟨x.val,x.val_lt⟩

private theorem short : ∀ (i : Fin 2) (j : Fin 5),
    projectedShort 11 transform i (Fin.castAdd 2 j) = 0 := by
  decide

private theorem tail : ∀ i j : Fin 2,
    projectedShort 11 transform i (Fin.natAdd 5 j) = if i = j then 1 else 0 := by
  decide

private def recover (r : Fin 462) : Fin 30 :=
  if r = 67 then 7 else 0

private theorem block00 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 0 j)) = 0 →
      address (recover (rowSlot 0 j)) = (11,rowSlot 0 j) := by decide

private theorem block01 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 1 j)) = 0 →
      address (recover (rowSlot 1 j)) = (11,rowSlot 1 j) := by decide

private theorem block02 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 2 j)) = 0 →
      address (recover (rowSlot 2 j)) = (11,rowSlot 2 j) := by decide

private theorem block03 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 3 j)) = 0 →
      address (recover (rowSlot 3 j)) = (11,rowSlot 3 j) := by decide

private theorem block04 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 4 j)) = 0 →
      address (recover (rowSlot 4 j)) = (11,rowSlot 4 j) := by decide

private theorem block05 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 5 j)) = 0 →
      address (recover (rowSlot 5 j)) = (11,rowSlot 5 j) := by decide

private theorem block06 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 6 j)) = 0 →
      address (recover (rowSlot 6 j)) = (11,rowSlot 6 j) := by decide

private theorem block07 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 7 j)) = 0 →
      address (recover (rowSlot 7 j)) = (11,rowSlot 7 j) := by decide

private theorem block08 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 8 j)) = 0 →
      address (recover (rowSlot 8 j)) = (11,rowSlot 8 j) := by decide

private theorem block09 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 9 j)) = 0 →
      address (recover (rowSlot 9 j)) = (11,rowSlot 9 j) := by decide

private theorem block10 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 10 j)) = 0 →
      address (recover (rowSlot 10 j)) = (11,rowSlot 10 j) := by decide

private theorem block11 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 11 j)) = 0 →
      address (recover (rowSlot 11 j)) = (11,rowSlot 11 j) := by decide

private theorem block12 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 12 j)) = 0 →
      address (recover (rowSlot 12 j)) = (11,rowSlot 12 j) := by decide

private theorem block13 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 13 j)) = 0 →
      address (recover (rowSlot 13 j)) = (11,rowSlot 13 j) := by decide

private theorem block14 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 14 j)) = 0 →
      address (recover (rowSlot 14 j)) = (11,rowSlot 14 j) := by decide

private theorem block15 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 15 j)) = 0 →
      address (recover (rowSlot 15 j)) = (11,rowSlot 15 j) := by decide

private theorem block16 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 16 j)) = 0 →
      address (recover (rowSlot 16 j)) = (11,rowSlot 16 j) := by decide

private theorem block17 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 17 j)) = 0 →
      address (recover (rowSlot 17 j)) = (11,rowSlot 17 j) := by decide

private theorem block18 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 18 j)) = 0 →
      address (recover (rowSlot 18 j)) = (11,rowSlot 18 j) := by decide

private theorem block19 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 19 j)) = 0 →
      address (recover (rowSlot 19 j)) = (11,rowSlot 19 j) := by decide

private theorem block20 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 20 j)) = 0 →
      address (recover (rowSlot 20 j)) = (11,rowSlot 20 j) := by decide

private theorem block21 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 21 j)) = 0 →
      address (recover (rowSlot 21 j)) = (11,rowSlot 21 j) := by decide

private theorem block22 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 22 j)) = 0 →
      address (recover (rowSlot 22 j)) = (11,rowSlot 22 j) := by decide

private theorem block23 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 23 j)) = 0 →
      address (recover (rowSlot 23 j)) = (11,rowSlot 23 j) := by decide

private theorem block24 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 24 j)) = 0 →
      address (recover (rowSlot 24 j)) = (11,rowSlot 24 j) := by decide

private theorem block25 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 25 j)) = 0 →
      address (recover (rowSlot 25 j)) = (11,rowSlot 25 j) := by decide

private theorem block26 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 26 j)) = 0 →
      address (recover (rowSlot 26 j)) = (11,rowSlot 26 j) := by decide

private theorem block27 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 27 j)) = 0 →
      address (recover (rowSlot 27 j)) = (11,rowSlot 27 j) := by decide

private theorem block28 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 28 j)) = 0 →
      address (recover (rowSlot 28 j)) = (11,rowSlot 28 j) := by decide

private theorem block29 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 29 j)) = 0 →
      address (recover (rowSlot 29 j)) = (11,rowSlot 29 j) := by decide

private theorem block30 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 30 j)) = 0 →
      address (recover (rowSlot 30 j)) = (11,rowSlot 30 j) := by decide

private theorem block31 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 31 j)) = 0 →
      address (recover (rowSlot 31 j)) = (11,rowSlot 31 j) := by decide

private theorem block32 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 32 j)) = 0 →
      address (recover (rowSlot 32 j)) = (11,rowSlot 32 j) := by decide

private theorem block33 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 33 j)) = 0 →
      address (recover (rowSlot 33 j)) = (11,rowSlot 33 j) := by decide

private theorem block34 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 34 j)) = 0 →
      address (recover (rowSlot 34 j)) = (11,rowSlot 34 j) := by decide

private theorem block35 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 35 j)) = 0 →
      address (recover (rowSlot 35 j)) = (11,rowSlot 35 j) := by decide

private theorem block36 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 36 j)) = 0 →
      address (recover (rowSlot 36 j)) = (11,rowSlot 36 j) := by decide

private theorem block37 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 37 j)) = 0 →
      address (recover (rowSlot 37 j)) = (11,rowSlot 37 j) := by decide

private theorem block38 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 38 j)) = 0 →
      address (recover (rowSlot 38 j)) = (11,rowSlot 38 j) := by decide

private theorem block39 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 39 j)) = 0 →
      address (recover (rowSlot 39 j)) = (11,rowSlot 39 j) := by decide

private theorem block40 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 40 j)) = 0 →
      address (recover (rowSlot 40 j)) = (11,rowSlot 40 j) := by decide

private theorem block41 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 41 j)) = 0 →
      address (recover (rowSlot 41 j)) = (11,rowSlot 41 j) := by decide

private theorem exhaust : ∀ r, detFive (smallBank projected r) = 0 → Has 11 r := by
  have cover : ∀ r, detFive (smallBank projected r) = 0 →
      address (recover r) = (11,r) := by
    apply rowBlocks
    intro i
    fin_cases i
    · exact block00
    · exact block01
    · exact block02
    · exact block03
    · exact block04
    · exact block05
    · exact block06
    · exact block07
    · exact block08
    · exact block09
    · exact block10
    · exact block11
    · exact block12
    · exact block13
    · exact block14
    · exact block15
    · exact block16
    · exact block17
    · exact block18
    · exact block19
    · exact block20
    · exact block21
    · exact block22
    · exact block23
    · exact block24
    · exact block25
    · exact block26
    · exact block27
    · exact block28
    · exact block29
    · exact block30
    · exact block31
    · exact block32
    · exact block33
    · exact block34
    · exact block35
    · exact block36
    · exact block37
    · exact block38
    · exact block39
    · exact block40
    · exact block41
  exact fun r hz => ⟨recover r,cover r hz⟩

theorem certified_address (r : Fin 462)
    (hz : (bank (24530 : L₃) (rowExponents r) (columns 11)).det = 0) :
    Has 11 r :=
  reject_by_projection 11 transform projected long short tail exhaust r hz

end Split11

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
