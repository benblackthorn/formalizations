module

public import Cyc22BandEight64FullSignedCompression

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

local notation "F₁₁" => ZMod 11

local notation "L₃" => ZMod 30097

namespace Split13

private def transform : ProjectionMatrix :=
  Matrix.of
   ![![4096,17368,28782,13227,8163,4457,21224,24772],
     ![19599,4115,17916,10640,13505,26302,27274,4609],
     ![29853,3397,26310,27398,17957,15490,24700,5414],
     ![15929,19330,4983,20756,3307,23230,10988,16353],
     ![9851,26681,7006,21002,23189,17289,2356,12370],
     ![29823,8525,25031,3676,7069,4238,6089,12079],
     ![29408,10521,12271,14528,7318,21319,9081,26090],
     ![11927,354,28186,9161,9783,8063,18676,18701]]

private def projected : ProjectionRows :=
  fun x => (![![1,0,0,0,0,0],
            ![0,1,0,0,0,0],
            ![0,0,1,0,0,0],
            ![0,0,0,1,0,0],
            ![0,0,0,0,1,0],
            ![0,0,0,0,0,1],
            ![24024,10548,14981,10111,17425,27829],
            ![23912,13849,9881,19379,5763,1162],
            ![8071,19675,18328,22901,29366,4672],
            ![20111,4357,21453,1254,9260,12882],
            ![2145,4285,12422,26891,12682,23245]] : Fin 11 → Fin 6 → L₃) ⟨x.val,x.val_lt⟩

private theorem long0 : ∀ j, projectedLong 13 transform 0 j = projected 0 j := by decide
private theorem long1 : ∀ j, projectedLong 13 transform 1 j = projected 1 j := by decide
private theorem long2 : ∀ j, projectedLong 13 transform 2 j = projected 2 j := by decide
private theorem long3 : ∀ j, projectedLong 13 transform 3 j = projected 3 j := by decide
private theorem long4 : ∀ j, projectedLong 13 transform 4 j = projected 4 j := by decide
private theorem long5 : ∀ j, projectedLong 13 transform 5 j = projected 5 j := by decide
private theorem long6 : ∀ j, projectedLong 13 transform 6 j = projected 6 j := by decide
private theorem long7 : ∀ j, projectedLong 13 transform 7 j = projected 7 j := by decide
private theorem long8 : ∀ j, projectedLong 13 transform 8 j = projected 8 j := by decide
private theorem long9 : ∀ j, projectedLong 13 transform 9 j = projected 9 j := by decide
private theorem long10 : ∀ j, projectedLong 13 transform 10 j = projected 10 j := by decide

private theorem long : ∀ x j, projectedLong 13 transform x j = projected x j := by
  intro x
  have all (i : Fin 11) : ∀ j,
      projectedLong 13 transform (i.val : F₁₁) j = projected (i.val : F₁₁) j := by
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

private theorem short : ∀ (i : Fin 2) (j : Fin 6),
    projectedShort 13 transform i (Fin.castAdd 2 j) = 0 := by
  decide

private theorem tail : ∀ i j : Fin 2,
    projectedShort 13 transform i (Fin.natAdd 6 j) = if i = j then 1 else 0 := by
  decide

private theorem block00 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 0 j)) = 0 →
      address (recoveryZero (rowSlot 0 j)) = (13,rowSlot 0 j) := by decide

private theorem block01 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 1 j)) = 0 →
      address (recoveryZero (rowSlot 1 j)) = (13,rowSlot 1 j) := by decide

private theorem block02 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 2 j)) = 0 →
      address (recoveryZero (rowSlot 2 j)) = (13,rowSlot 2 j) := by decide

private theorem block03 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 3 j)) = 0 →
      address (recoveryZero (rowSlot 3 j)) = (13,rowSlot 3 j) := by decide

private theorem block04 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 4 j)) = 0 →
      address (recoveryZero (rowSlot 4 j)) = (13,rowSlot 4 j) := by decide

private theorem block05 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 5 j)) = 0 →
      address (recoveryZero (rowSlot 5 j)) = (13,rowSlot 5 j) := by decide

private theorem block06 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 6 j)) = 0 →
      address (recoveryZero (rowSlot 6 j)) = (13,rowSlot 6 j) := by decide

private theorem block07 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 7 j)) = 0 →
      address (recoveryZero (rowSlot 7 j)) = (13,rowSlot 7 j) := by decide

private theorem block08 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 8 j)) = 0 →
      address (recoveryZero (rowSlot 8 j)) = (13,rowSlot 8 j) := by decide

private theorem block09 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 9 j)) = 0 →
      address (recoveryZero (rowSlot 9 j)) = (13,rowSlot 9 j) := by decide

private theorem block10 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 10 j)) = 0 →
      address (recoveryZero (rowSlot 10 j)) = (13,rowSlot 10 j) := by decide

private theorem block11 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 11 j)) = 0 →
      address (recoveryZero (rowSlot 11 j)) = (13,rowSlot 11 j) := by decide

private theorem block12 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 12 j)) = 0 →
      address (recoveryZero (rowSlot 12 j)) = (13,rowSlot 12 j) := by decide

private theorem block13 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 13 j)) = 0 →
      address (recoveryZero (rowSlot 13 j)) = (13,rowSlot 13 j) := by decide

private theorem block14 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 14 j)) = 0 →
      address (recoveryZero (rowSlot 14 j)) = (13,rowSlot 14 j) := by decide

private theorem block15 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 15 j)) = 0 →
      address (recoveryZero (rowSlot 15 j)) = (13,rowSlot 15 j) := by decide

private theorem block16 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 16 j)) = 0 →
      address (recoveryZero (rowSlot 16 j)) = (13,rowSlot 16 j) := by decide

private theorem block17 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 17 j)) = 0 →
      address (recoveryZero (rowSlot 17 j)) = (13,rowSlot 17 j) := by decide

private theorem block18 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 18 j)) = 0 →
      address (recoveryZero (rowSlot 18 j)) = (13,rowSlot 18 j) := by decide

private theorem block19 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 19 j)) = 0 →
      address (recoveryZero (rowSlot 19 j)) = (13,rowSlot 19 j) := by decide

private theorem block20 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 20 j)) = 0 →
      address (recoveryZero (rowSlot 20 j)) = (13,rowSlot 20 j) := by decide

private theorem block21 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 21 j)) = 0 →
      address (recoveryZero (rowSlot 21 j)) = (13,rowSlot 21 j) := by decide

private theorem block22 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 22 j)) = 0 →
      address (recoveryZero (rowSlot 22 j)) = (13,rowSlot 22 j) := by decide

private theorem block23 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 23 j)) = 0 →
      address (recoveryZero (rowSlot 23 j)) = (13,rowSlot 23 j) := by decide

private theorem block24 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 24 j)) = 0 →
      address (recoveryZero (rowSlot 24 j)) = (13,rowSlot 24 j) := by decide

private theorem block25 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 25 j)) = 0 →
      address (recoveryZero (rowSlot 25 j)) = (13,rowSlot 25 j) := by decide

private theorem block26 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 26 j)) = 0 →
      address (recoveryZero (rowSlot 26 j)) = (13,rowSlot 26 j) := by decide

private theorem block27 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 27 j)) = 0 →
      address (recoveryZero (rowSlot 27 j)) = (13,rowSlot 27 j) := by decide

private theorem block28 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 28 j)) = 0 →
      address (recoveryZero (rowSlot 28 j)) = (13,rowSlot 28 j) := by decide

private theorem block29 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 29 j)) = 0 →
      address (recoveryZero (rowSlot 29 j)) = (13,rowSlot 29 j) := by decide

private theorem block30 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 30 j)) = 0 →
      address (recoveryZero (rowSlot 30 j)) = (13,rowSlot 30 j) := by decide

private theorem block31 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 31 j)) = 0 →
      address (recoveryZero (rowSlot 31 j)) = (13,rowSlot 31 j) := by decide

private theorem block32 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 32 j)) = 0 →
      address (recoveryZero (rowSlot 32 j)) = (13,rowSlot 32 j) := by decide

private theorem block33 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 33 j)) = 0 →
      address (recoveryZero (rowSlot 33 j)) = (13,rowSlot 33 j) := by decide

private theorem block34 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 34 j)) = 0 →
      address (recoveryZero (rowSlot 34 j)) = (13,rowSlot 34 j) := by decide

private theorem block35 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 35 j)) = 0 →
      address (recoveryZero (rowSlot 35 j)) = (13,rowSlot 35 j) := by decide

private theorem block36 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 36 j)) = 0 →
      address (recoveryZero (rowSlot 36 j)) = (13,rowSlot 36 j) := by decide

private theorem block37 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 37 j)) = 0 →
      address (recoveryZero (rowSlot 37 j)) = (13,rowSlot 37 j) := by decide

private theorem block38 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 38 j)) = 0 →
      address (recoveryZero (rowSlot 38 j)) = (13,rowSlot 38 j) := by decide

private theorem block39 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 39 j)) = 0 →
      address (recoveryZero (rowSlot 39 j)) = (13,rowSlot 39 j) := by decide

private theorem block40 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 40 j)) = 0 →
      address (recoveryZero (rowSlot 40 j)) = (13,rowSlot 40 j) := by decide

private theorem block41 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 41 j)) = 0 →
      address (recoveryZero (rowSlot 41 j)) = (13,rowSlot 41 j) := by decide

private theorem exhaust : ∀ r, detSix (smallBank projected r) = 0 → Has 13 r := by
  have cover : ∀ r, detSix (smallBank projected r) = 0 →
      address (recoveryZero r) = (13,r) := by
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
  exact fun r hz => ⟨recoveryZero r,cover r hz⟩

theorem certified_address (r : Fin 462)
    (hz : (bank (24530 : L₃) (rowExponents r) (columns 13)).det = 0) :
    Has 13 r :=
  reject_by_projection 13 transform projected long short tail exhaust r hz

end Split13

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
