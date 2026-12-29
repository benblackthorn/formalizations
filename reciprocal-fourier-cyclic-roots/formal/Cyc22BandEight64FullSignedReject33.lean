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

namespace Split33

private def transform : ProjectionMatrix :=
  Matrix.of
   ![![18380,7760,2192,8459,26920,24984,10190,20901],
     ![2435,248,25172,28147,726,6156,12752,20556],
     ![10487,24955,19625,22585,3162,18219,22299,1508],
     ![14240,16837,10539,28117,24371,4253,10635,6145],
     ![29555,13385,9190,4651,20960,20165,16050,21839],
     ![14611,548,3128,543,23225,27397,18430,23950],
     ![6789,2685,18322,895,11887,23371,2537,2513],
     ![23892,23873,2123,26991,9137,25940,27495,22976]]

private def projected : ProjectionRows :=
  fun x => (![![1,0,0,0,0,0],
            ![0,1,0,0,0,0],
            ![0,0,1,0,0,0],
            ![0,0,0,1,0,0],
            ![0,0,0,0,1,0],
            ![0,0,0,0,0,1],
            ![11207,7402,26098,27656,4246,1089],
            ![6297,4796,15963,25209,5246,26017],
            ![7560,26639,11254,12304,9549,5314],
            ![20915,22792,7567,13234,28270,20300],
            ![14214,28661,29408,11887,12882,7473]] : Fin 11 → Fin 6 → L₃) ⟨x.val,x.val_lt⟩

private theorem long0 : ∀ j, projectedLong 33 transform 0 j = projected 0 j := by decide
private theorem long1 : ∀ j, projectedLong 33 transform 1 j = projected 1 j := by decide
private theorem long2 : ∀ j, projectedLong 33 transform 2 j = projected 2 j := by decide
private theorem long3 : ∀ j, projectedLong 33 transform 3 j = projected 3 j := by decide
private theorem long4 : ∀ j, projectedLong 33 transform 4 j = projected 4 j := by decide
private theorem long5 : ∀ j, projectedLong 33 transform 5 j = projected 5 j := by decide
private theorem long6 : ∀ j, projectedLong 33 transform 6 j = projected 6 j := by decide
private theorem long7 : ∀ j, projectedLong 33 transform 7 j = projected 7 j := by decide
private theorem long8 : ∀ j, projectedLong 33 transform 8 j = projected 8 j := by decide
private theorem long9 : ∀ j, projectedLong 33 transform 9 j = projected 9 j := by decide
private theorem long10 : ∀ j, projectedLong 33 transform 10 j = projected 10 j := by decide

private theorem long : ∀ x j, projectedLong 33 transform x j = projected x j := by
  intro x
  have all (i : Fin 11) : ∀ j,
      projectedLong 33 transform (i.val : F₁₁) j = projected (i.val : F₁₁) j := by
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
    projectedShort 33 transform i (Fin.castAdd 2 j) = 0 := by
  decide

private theorem tail : ∀ i j : Fin 2,
    projectedShort 33 transform i (Fin.natAdd 6 j) = if i = j then 1 else 0 := by
  decide

private theorem block00 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 0 j)) = 0 →
      address (recoveryZero (rowSlot 0 j)) = (33,rowSlot 0 j) := by decide

private theorem block01 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 1 j)) = 0 →
      address (recoveryZero (rowSlot 1 j)) = (33,rowSlot 1 j) := by decide

private theorem block02 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 2 j)) = 0 →
      address (recoveryZero (rowSlot 2 j)) = (33,rowSlot 2 j) := by decide

private theorem block03 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 3 j)) = 0 →
      address (recoveryZero (rowSlot 3 j)) = (33,rowSlot 3 j) := by decide

private theorem block04 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 4 j)) = 0 →
      address (recoveryZero (rowSlot 4 j)) = (33,rowSlot 4 j) := by decide

private theorem block05 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 5 j)) = 0 →
      address (recoveryZero (rowSlot 5 j)) = (33,rowSlot 5 j) := by decide

private theorem block06 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 6 j)) = 0 →
      address (recoveryZero (rowSlot 6 j)) = (33,rowSlot 6 j) := by decide

private theorem block07 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 7 j)) = 0 →
      address (recoveryZero (rowSlot 7 j)) = (33,rowSlot 7 j) := by decide

private theorem block08 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 8 j)) = 0 →
      address (recoveryZero (rowSlot 8 j)) = (33,rowSlot 8 j) := by decide

private theorem block09 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 9 j)) = 0 →
      address (recoveryZero (rowSlot 9 j)) = (33,rowSlot 9 j) := by decide

private theorem block10 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 10 j)) = 0 →
      address (recoveryZero (rowSlot 10 j)) = (33,rowSlot 10 j) := by decide

private theorem block11 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 11 j)) = 0 →
      address (recoveryZero (rowSlot 11 j)) = (33,rowSlot 11 j) := by decide

private theorem block12 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 12 j)) = 0 →
      address (recoveryZero (rowSlot 12 j)) = (33,rowSlot 12 j) := by decide

private theorem block13 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 13 j)) = 0 →
      address (recoveryZero (rowSlot 13 j)) = (33,rowSlot 13 j) := by decide

private theorem block14 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 14 j)) = 0 →
      address (recoveryZero (rowSlot 14 j)) = (33,rowSlot 14 j) := by decide

private theorem block15 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 15 j)) = 0 →
      address (recoveryZero (rowSlot 15 j)) = (33,rowSlot 15 j) := by decide

private theorem block16 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 16 j)) = 0 →
      address (recoveryZero (rowSlot 16 j)) = (33,rowSlot 16 j) := by decide

private theorem block17 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 17 j)) = 0 →
      address (recoveryZero (rowSlot 17 j)) = (33,rowSlot 17 j) := by decide

private theorem block18 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 18 j)) = 0 →
      address (recoveryZero (rowSlot 18 j)) = (33,rowSlot 18 j) := by decide

private theorem block19 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 19 j)) = 0 →
      address (recoveryZero (rowSlot 19 j)) = (33,rowSlot 19 j) := by decide

private theorem block20 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 20 j)) = 0 →
      address (recoveryZero (rowSlot 20 j)) = (33,rowSlot 20 j) := by decide

private theorem block21 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 21 j)) = 0 →
      address (recoveryZero (rowSlot 21 j)) = (33,rowSlot 21 j) := by decide

private theorem block22 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 22 j)) = 0 →
      address (recoveryZero (rowSlot 22 j)) = (33,rowSlot 22 j) := by decide

private theorem block23 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 23 j)) = 0 →
      address (recoveryZero (rowSlot 23 j)) = (33,rowSlot 23 j) := by decide

private theorem block24 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 24 j)) = 0 →
      address (recoveryZero (rowSlot 24 j)) = (33,rowSlot 24 j) := by decide

private theorem block25 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 25 j)) = 0 →
      address (recoveryZero (rowSlot 25 j)) = (33,rowSlot 25 j) := by decide

private theorem block26 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 26 j)) = 0 →
      address (recoveryZero (rowSlot 26 j)) = (33,rowSlot 26 j) := by decide

private theorem block27 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 27 j)) = 0 →
      address (recoveryZero (rowSlot 27 j)) = (33,rowSlot 27 j) := by decide

private theorem block28 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 28 j)) = 0 →
      address (recoveryZero (rowSlot 28 j)) = (33,rowSlot 28 j) := by decide

private theorem block29 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 29 j)) = 0 →
      address (recoveryZero (rowSlot 29 j)) = (33,rowSlot 29 j) := by decide

private theorem block30 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 30 j)) = 0 →
      address (recoveryZero (rowSlot 30 j)) = (33,rowSlot 30 j) := by decide

private theorem block31 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 31 j)) = 0 →
      address (recoveryZero (rowSlot 31 j)) = (33,rowSlot 31 j) := by decide

private theorem block32 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 32 j)) = 0 →
      address (recoveryZero (rowSlot 32 j)) = (33,rowSlot 32 j) := by decide

private theorem block33 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 33 j)) = 0 →
      address (recoveryZero (rowSlot 33 j)) = (33,rowSlot 33 j) := by decide

private theorem block34 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 34 j)) = 0 →
      address (recoveryZero (rowSlot 34 j)) = (33,rowSlot 34 j) := by decide

private theorem block35 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 35 j)) = 0 →
      address (recoveryZero (rowSlot 35 j)) = (33,rowSlot 35 j) := by decide

private theorem block36 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 36 j)) = 0 →
      address (recoveryZero (rowSlot 36 j)) = (33,rowSlot 36 j) := by decide

private theorem block37 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 37 j)) = 0 →
      address (recoveryZero (rowSlot 37 j)) = (33,rowSlot 37 j) := by decide

private theorem block38 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 38 j)) = 0 →
      address (recoveryZero (rowSlot 38 j)) = (33,rowSlot 38 j) := by decide

private theorem block39 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 39 j)) = 0 →
      address (recoveryZero (rowSlot 39 j)) = (33,rowSlot 39 j) := by decide

private theorem block40 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 40 j)) = 0 →
      address (recoveryZero (rowSlot 40 j)) = (33,rowSlot 40 j) := by decide

private theorem block41 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 41 j)) = 0 →
      address (recoveryZero (rowSlot 41 j)) = (33,rowSlot 41 j) := by decide

private theorem exhaust : ∀ r, detSix (smallBank projected r) = 0 → Has 33 r := by
  have cover : ∀ r, detSix (smallBank projected r) = 0 →
      address (recoveryZero r) = (33,r) := by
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
    (hz : (bank (24530 : L₃) (rowExponents r) (columns 33)).det = 0) :
    Has 33 r :=
  reject_by_projection 33 transform projected long short tail exhaust r hz

end Split33

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
