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

namespace Split26

private def transform : ProjectionMatrix :=
  Matrix.of
   ![![14732,10022,3214,22380,27730,17849,16380,19353],
     ![14850,2344,18437,17910,24243,16837,5695,28732],
     ![6413,21846,22900,1544,330,21426,18043,26319],
     ![24102,15869,24571,15714,1842,11523,3552,29875],
     ![16965,14048,29023,8724,7137,3441,22785,26455],
     ![2487,4436,17086,22026,17768,15122,20407,28421],
     ![13076,19603,15700,28585,10264,6030,12890,20174],
     ![27764,2123,19554,3505,977,28160,20636,1253]]

private def projected : ProjectionRows :=
  fun x => (![![1,0,0,0,0,0],
            ![0,1,0,0,0,0],
            ![0,0,1,0,0,0],
            ![0,0,0,1,0,0],
            ![0,0,0,0,1,0],
            ![0,0,0,0,0,1],
            ![28485,4347,8071,18460,6373,26487],
            ![29226,963,28515,11108,14586,20012],
            ![29696,25748,23223,10745,24048,7590],
            ![26884,5443,9993,11052,21260,2061],
            ![12129,27735,8674,14501,12239,11797]] : Fin 11 → Fin 6 → L₃) ⟨x.val,x.val_lt⟩

private theorem long0 : ∀ j, projectedLong 26 transform 0 j = projected 0 j := by decide
private theorem long1 : ∀ j, projectedLong 26 transform 1 j = projected 1 j := by decide
private theorem long2 : ∀ j, projectedLong 26 transform 2 j = projected 2 j := by decide
private theorem long3 : ∀ j, projectedLong 26 transform 3 j = projected 3 j := by decide
private theorem long4 : ∀ j, projectedLong 26 transform 4 j = projected 4 j := by decide
private theorem long5 : ∀ j, projectedLong 26 transform 5 j = projected 5 j := by decide
private theorem long6 : ∀ j, projectedLong 26 transform 6 j = projected 6 j := by decide
private theorem long7 : ∀ j, projectedLong 26 transform 7 j = projected 7 j := by decide
private theorem long8 : ∀ j, projectedLong 26 transform 8 j = projected 8 j := by decide
private theorem long9 : ∀ j, projectedLong 26 transform 9 j = projected 9 j := by decide
private theorem long10 : ∀ j, projectedLong 26 transform 10 j = projected 10 j := by decide

private theorem long : ∀ x j, projectedLong 26 transform x j = projected x j := by
  intro x
  have all (i : Fin 11) : ∀ j,
      projectedLong 26 transform (i.val : F₁₁) j = projected (i.val : F₁₁) j := by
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
    projectedShort 26 transform i (Fin.castAdd 2 j) = 0 := by
  decide

private theorem tail : ∀ i j : Fin 2,
    projectedShort 26 transform i (Fin.natAdd 6 j) = if i = j then 1 else 0 := by
  decide

private def recover (r : Fin 462) : Fin 67 :=
  if r = 31 then 28 else
  if r = 32 then 29 else
  if r = 35 then 30 else
  if r = 54 then 31 else
  if r = 87 then 32 else
  if r = 109 then 33 else
  if r = 139 then 34 else
  if r = 179 then 35 else
  if r = 290 then 36 else
  if r = 305 then 37 else
  if r = 374 then 38 else 0

private theorem block00 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 0 j)) = 0 →
      address (recover (rowSlot 0 j)) = (26,rowSlot 0 j) := by decide

private theorem block01 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 1 j)) = 0 →
      address (recover (rowSlot 1 j)) = (26,rowSlot 1 j) := by decide

private theorem block02 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 2 j)) = 0 →
      address (recover (rowSlot 2 j)) = (26,rowSlot 2 j) := by decide

private theorem block03 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 3 j)) = 0 →
      address (recover (rowSlot 3 j)) = (26,rowSlot 3 j) := by decide

private theorem block04 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 4 j)) = 0 →
      address (recover (rowSlot 4 j)) = (26,rowSlot 4 j) := by decide

private theorem block05 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 5 j)) = 0 →
      address (recover (rowSlot 5 j)) = (26,rowSlot 5 j) := by decide

private theorem block06 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 6 j)) = 0 →
      address (recover (rowSlot 6 j)) = (26,rowSlot 6 j) := by decide

private theorem block07 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 7 j)) = 0 →
      address (recover (rowSlot 7 j)) = (26,rowSlot 7 j) := by decide

private theorem block08 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 8 j)) = 0 →
      address (recover (rowSlot 8 j)) = (26,rowSlot 8 j) := by decide

private theorem block09 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 9 j)) = 0 →
      address (recover (rowSlot 9 j)) = (26,rowSlot 9 j) := by decide

private theorem block10 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 10 j)) = 0 →
      address (recover (rowSlot 10 j)) = (26,rowSlot 10 j) := by decide

private theorem block11 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 11 j)) = 0 →
      address (recover (rowSlot 11 j)) = (26,rowSlot 11 j) := by decide

private theorem block12 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 12 j)) = 0 →
      address (recover (rowSlot 12 j)) = (26,rowSlot 12 j) := by decide

private theorem block13 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 13 j)) = 0 →
      address (recover (rowSlot 13 j)) = (26,rowSlot 13 j) := by decide

private theorem block14 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 14 j)) = 0 →
      address (recover (rowSlot 14 j)) = (26,rowSlot 14 j) := by decide

private theorem block15 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 15 j)) = 0 →
      address (recover (rowSlot 15 j)) = (26,rowSlot 15 j) := by decide

private theorem block16 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 16 j)) = 0 →
      address (recover (rowSlot 16 j)) = (26,rowSlot 16 j) := by decide

private theorem block17 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 17 j)) = 0 →
      address (recover (rowSlot 17 j)) = (26,rowSlot 17 j) := by decide

private theorem block18 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 18 j)) = 0 →
      address (recover (rowSlot 18 j)) = (26,rowSlot 18 j) := by decide

private theorem block19 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 19 j)) = 0 →
      address (recover (rowSlot 19 j)) = (26,rowSlot 19 j) := by decide

private theorem block20 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 20 j)) = 0 →
      address (recover (rowSlot 20 j)) = (26,rowSlot 20 j) := by decide

private theorem block21 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 21 j)) = 0 →
      address (recover (rowSlot 21 j)) = (26,rowSlot 21 j) := by decide

private theorem block22 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 22 j)) = 0 →
      address (recover (rowSlot 22 j)) = (26,rowSlot 22 j) := by decide

private theorem block23 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 23 j)) = 0 →
      address (recover (rowSlot 23 j)) = (26,rowSlot 23 j) := by decide

private theorem block24 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 24 j)) = 0 →
      address (recover (rowSlot 24 j)) = (26,rowSlot 24 j) := by decide

private theorem block25 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 25 j)) = 0 →
      address (recover (rowSlot 25 j)) = (26,rowSlot 25 j) := by decide

private theorem block26 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 26 j)) = 0 →
      address (recover (rowSlot 26 j)) = (26,rowSlot 26 j) := by decide

private theorem block27 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 27 j)) = 0 →
      address (recover (rowSlot 27 j)) = (26,rowSlot 27 j) := by decide

private theorem block28 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 28 j)) = 0 →
      address (recover (rowSlot 28 j)) = (26,rowSlot 28 j) := by decide

private theorem block29 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 29 j)) = 0 →
      address (recover (rowSlot 29 j)) = (26,rowSlot 29 j) := by decide

private theorem block30 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 30 j)) = 0 →
      address (recover (rowSlot 30 j)) = (26,rowSlot 30 j) := by decide

private theorem block31 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 31 j)) = 0 →
      address (recover (rowSlot 31 j)) = (26,rowSlot 31 j) := by decide

private theorem block32 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 32 j)) = 0 →
      address (recover (rowSlot 32 j)) = (26,rowSlot 32 j) := by decide

private theorem block33 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 33 j)) = 0 →
      address (recover (rowSlot 33 j)) = (26,rowSlot 33 j) := by decide

private theorem block34 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 34 j)) = 0 →
      address (recover (rowSlot 34 j)) = (26,rowSlot 34 j) := by decide

private theorem block35 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 35 j)) = 0 →
      address (recover (rowSlot 35 j)) = (26,rowSlot 35 j) := by decide

private theorem block36 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 36 j)) = 0 →
      address (recover (rowSlot 36 j)) = (26,rowSlot 36 j) := by decide

private theorem block37 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 37 j)) = 0 →
      address (recover (rowSlot 37 j)) = (26,rowSlot 37 j) := by decide

private theorem block38 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 38 j)) = 0 →
      address (recover (rowSlot 38 j)) = (26,rowSlot 38 j) := by decide

private theorem block39 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 39 j)) = 0 →
      address (recover (rowSlot 39 j)) = (26,rowSlot 39 j) := by decide

private theorem block40 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 40 j)) = 0 →
      address (recover (rowSlot 40 j)) = (26,rowSlot 40 j) := by decide

private theorem block41 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 41 j)) = 0 →
      address (recover (rowSlot 41 j)) = (26,rowSlot 41 j) := by decide

private theorem exhaust : ∀ r, detSix (smallBank projected r) = 0 → Has 26 r := by
  have cover : ∀ r, detSix (smallBank projected r) = 0 →
      address (recover r) = (26,r) := by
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
    (hz : (bank (24530 : L₃) (rowExponents r) (columns 26)).det = 0) :
    Has 26 r :=
  reject_by_projection 26 transform projected long short tail exhaust r hz

end Split26

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
