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

namespace Split09

private def transform : ProjectionMatrix :=
  Matrix.of
   ![![16835,396,2084,7741,26654,8622,7659,20301],
     ![15379,4438,23441,5136,19099,10976,27852,14067],
     ![17353,14237,17712,25537,9284,24385,5321,6559],
     ![1985,17949,26043,21652,3952,28471,24998,25435],
     ![16539,15608,21950,16030,8176,14165,15140,12780],
     ![3641,15820,10187,10867,8719,5255,5228,477],
     ![24696,8553,26474,26395,14320,13778,9286,26983],
     ![23961,13290,22594,7030,87,14736,24904,13786]]

private def projected : ProjectionRows :=
  fun x => (![![1,0,0,0,0,0],
            ![0,1,0,0,0,0],
            ![0,0,1,0,0,0],
            ![0,0,0,1,0,0],
            ![0,0,0,0,1,0],
            ![0,0,0,0,0,1],
            ![26288,11990,21879,1067,29796,11822],
            ![7558,13989,17647,3284,2137,9141],
            ![26021,21795,28293,24463,4413,26087],
            ![1124,22114,2837,19430,29780,26665],
            ![3805,24758,12461,6809,16388,21126]] : Fin 11 → Fin 6 → L₃) ⟨x.val,x.val_lt⟩

private theorem long0 : ∀ j, projectedLong 9 transform 0 j = projected 0 j := by decide
private theorem long1 : ∀ j, projectedLong 9 transform 1 j = projected 1 j := by decide
private theorem long2 : ∀ j, projectedLong 9 transform 2 j = projected 2 j := by decide
private theorem long3 : ∀ j, projectedLong 9 transform 3 j = projected 3 j := by decide
private theorem long4 : ∀ j, projectedLong 9 transform 4 j = projected 4 j := by decide
private theorem long5 : ∀ j, projectedLong 9 transform 5 j = projected 5 j := by decide
private theorem long6 : ∀ j, projectedLong 9 transform 6 j = projected 6 j := by decide
private theorem long7 : ∀ j, projectedLong 9 transform 7 j = projected 7 j := by decide
private theorem long8 : ∀ j, projectedLong 9 transform 8 j = projected 8 j := by decide
private theorem long9 : ∀ j, projectedLong 9 transform 9 j = projected 9 j := by decide
private theorem long10 : ∀ j, projectedLong 9 transform 10 j = projected 10 j := by decide

private theorem long : ∀ x j, projectedLong 9 transform x j = projected x j := by
  intro x
  have all (i : Fin 11) : ∀ j,
      projectedLong 9 transform (i.val : F₁₁) j = projected (i.val : F₁₁) j := by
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
    projectedShort 9 transform i (Fin.castAdd 2 j) = 0 := by
  decide

private theorem tail : ∀ i j : Fin 2,
    projectedShort 9 transform i (Fin.natAdd 6 j) = if i = j then 1 else 0 := by
  decide

private theorem block00 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 0 j)) = 0 →
      address (recoveryZero (rowSlot 0 j)) = (9,rowSlot 0 j) := by decide

private theorem block01 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 1 j)) = 0 →
      address (recoveryZero (rowSlot 1 j)) = (9,rowSlot 1 j) := by decide

private theorem block02 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 2 j)) = 0 →
      address (recoveryZero (rowSlot 2 j)) = (9,rowSlot 2 j) := by decide

private theorem block03 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 3 j)) = 0 →
      address (recoveryZero (rowSlot 3 j)) = (9,rowSlot 3 j) := by decide

private theorem block04 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 4 j)) = 0 →
      address (recoveryZero (rowSlot 4 j)) = (9,rowSlot 4 j) := by decide

private theorem block05 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 5 j)) = 0 →
      address (recoveryZero (rowSlot 5 j)) = (9,rowSlot 5 j) := by decide

private theorem block06 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 6 j)) = 0 →
      address (recoveryZero (rowSlot 6 j)) = (9,rowSlot 6 j) := by decide

private theorem block07 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 7 j)) = 0 →
      address (recoveryZero (rowSlot 7 j)) = (9,rowSlot 7 j) := by decide

private theorem block08 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 8 j)) = 0 →
      address (recoveryZero (rowSlot 8 j)) = (9,rowSlot 8 j) := by decide

private theorem block09 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 9 j)) = 0 →
      address (recoveryZero (rowSlot 9 j)) = (9,rowSlot 9 j) := by decide

private theorem block10 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 10 j)) = 0 →
      address (recoveryZero (rowSlot 10 j)) = (9,rowSlot 10 j) := by decide

private theorem block11 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 11 j)) = 0 →
      address (recoveryZero (rowSlot 11 j)) = (9,rowSlot 11 j) := by decide

private theorem block12 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 12 j)) = 0 →
      address (recoveryZero (rowSlot 12 j)) = (9,rowSlot 12 j) := by decide

private theorem block13 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 13 j)) = 0 →
      address (recoveryZero (rowSlot 13 j)) = (9,rowSlot 13 j) := by decide

private theorem block14 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 14 j)) = 0 →
      address (recoveryZero (rowSlot 14 j)) = (9,rowSlot 14 j) := by decide

private theorem block15 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 15 j)) = 0 →
      address (recoveryZero (rowSlot 15 j)) = (9,rowSlot 15 j) := by decide

private theorem block16 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 16 j)) = 0 →
      address (recoveryZero (rowSlot 16 j)) = (9,rowSlot 16 j) := by decide

private theorem block17 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 17 j)) = 0 →
      address (recoveryZero (rowSlot 17 j)) = (9,rowSlot 17 j) := by decide

private theorem block18 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 18 j)) = 0 →
      address (recoveryZero (rowSlot 18 j)) = (9,rowSlot 18 j) := by decide

private theorem block19 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 19 j)) = 0 →
      address (recoveryZero (rowSlot 19 j)) = (9,rowSlot 19 j) := by decide

private theorem block20 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 20 j)) = 0 →
      address (recoveryZero (rowSlot 20 j)) = (9,rowSlot 20 j) := by decide

private theorem block21 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 21 j)) = 0 →
      address (recoveryZero (rowSlot 21 j)) = (9,rowSlot 21 j) := by decide

private theorem block22 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 22 j)) = 0 →
      address (recoveryZero (rowSlot 22 j)) = (9,rowSlot 22 j) := by decide

private theorem block23 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 23 j)) = 0 →
      address (recoveryZero (rowSlot 23 j)) = (9,rowSlot 23 j) := by decide

private theorem block24 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 24 j)) = 0 →
      address (recoveryZero (rowSlot 24 j)) = (9,rowSlot 24 j) := by decide

private theorem block25 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 25 j)) = 0 →
      address (recoveryZero (rowSlot 25 j)) = (9,rowSlot 25 j) := by decide

private theorem block26 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 26 j)) = 0 →
      address (recoveryZero (rowSlot 26 j)) = (9,rowSlot 26 j) := by decide

private theorem block27 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 27 j)) = 0 →
      address (recoveryZero (rowSlot 27 j)) = (9,rowSlot 27 j) := by decide

private theorem block28 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 28 j)) = 0 →
      address (recoveryZero (rowSlot 28 j)) = (9,rowSlot 28 j) := by decide

private theorem block29 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 29 j)) = 0 →
      address (recoveryZero (rowSlot 29 j)) = (9,rowSlot 29 j) := by decide

private theorem block30 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 30 j)) = 0 →
      address (recoveryZero (rowSlot 30 j)) = (9,rowSlot 30 j) := by decide

private theorem block31 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 31 j)) = 0 →
      address (recoveryZero (rowSlot 31 j)) = (9,rowSlot 31 j) := by decide

private theorem block32 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 32 j)) = 0 →
      address (recoveryZero (rowSlot 32 j)) = (9,rowSlot 32 j) := by decide

private theorem block33 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 33 j)) = 0 →
      address (recoveryZero (rowSlot 33 j)) = (9,rowSlot 33 j) := by decide

private theorem block34 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 34 j)) = 0 →
      address (recoveryZero (rowSlot 34 j)) = (9,rowSlot 34 j) := by decide

private theorem block35 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 35 j)) = 0 →
      address (recoveryZero (rowSlot 35 j)) = (9,rowSlot 35 j) := by decide

private theorem block36 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 36 j)) = 0 →
      address (recoveryZero (rowSlot 36 j)) = (9,rowSlot 36 j) := by decide

private theorem block37 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 37 j)) = 0 →
      address (recoveryZero (rowSlot 37 j)) = (9,rowSlot 37 j) := by decide

private theorem block38 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 38 j)) = 0 →
      address (recoveryZero (rowSlot 38 j)) = (9,rowSlot 38 j) := by decide

private theorem block39 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 39 j)) = 0 →
      address (recoveryZero (rowSlot 39 j)) = (9,rowSlot 39 j) := by decide

private theorem block40 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 40 j)) = 0 →
      address (recoveryZero (rowSlot 40 j)) = (9,rowSlot 40 j) := by decide

private theorem block41 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 41 j)) = 0 →
      address (recoveryZero (rowSlot 41 j)) = (9,rowSlot 41 j) := by decide

private theorem exhaust : ∀ r, detSix (smallBank projected r) = 0 → Has 9 r := by
  have cover : ∀ r, detSix (smallBank projected r) = 0 →
      address (recoveryZero r) = (9,r) := by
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
    (hz : (bank (24530 : L₃) (rowExponents r) (columns 9)).det = 0) :
    Has 9 r :=
  reject_by_projection 9 transform projected long short tail exhaust r hz

end Split09

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
