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

namespace Split34

private def transform : ProjectionMatrix :=
  Matrix.of
   ![![23374,29592,17985,4855,17135,17374,22238,8799],
     ![15867,15213,5822,11732,12847,27450,28278,23274],
     ![31,17739,5010,11319,19322,8162,1983,20762],
     ![27488,5488,20913,17435,17448,16755,19117,21480],
     ![24404,13896,12294,23501,1612,8837,8260,10522],
     ![23020,28451,12227,4611,28690,25262,8239,26313],
     ![15007,24689,4781,21388,8464,18449,16505,22499],
     ![21295,15417,11259,25547,14870,28196,15768,16836]]

private def projected : ProjectionRows :=
  fun x => (![![1,0,0,0,0,0],
            ![0,1,0,0,0,0],
            ![0,0,1,0,0,0],
            ![0,0,0,1,0,0],
            ![0,0,0,0,1,0],
            ![0,0,0,0,0,1],
            ![20319,11309,3699,14527,8449,1685],
            ![21328,25412,6903,28411,12436,9776],
            ![29509,10477,20199,30096,1971,24712],
            ![26986,28973,1857,18072,6201,17663],
            ![22245,14119,27535,29281,1039,6357]] : Fin 11 → Fin 6 → L₃) ⟨x.val,x.val_lt⟩

private theorem long0 : ∀ j, projectedLong 34 transform 0 j = projected 0 j := by decide
private theorem long1 : ∀ j, projectedLong 34 transform 1 j = projected 1 j := by decide
private theorem long2 : ∀ j, projectedLong 34 transform 2 j = projected 2 j := by decide
private theorem long3 : ∀ j, projectedLong 34 transform 3 j = projected 3 j := by decide
private theorem long4 : ∀ j, projectedLong 34 transform 4 j = projected 4 j := by decide
private theorem long5 : ∀ j, projectedLong 34 transform 5 j = projected 5 j := by decide
private theorem long6 : ∀ j, projectedLong 34 transform 6 j = projected 6 j := by decide
private theorem long7 : ∀ j, projectedLong 34 transform 7 j = projected 7 j := by decide
private theorem long8 : ∀ j, projectedLong 34 transform 8 j = projected 8 j := by decide
private theorem long9 : ∀ j, projectedLong 34 transform 9 j = projected 9 j := by decide
private theorem long10 : ∀ j, projectedLong 34 transform 10 j = projected 10 j := by decide

private theorem long : ∀ x j, projectedLong 34 transform x j = projected x j := by
  intro x
  have all (i : Fin 11) : ∀ j,
      projectedLong 34 transform (i.val : F₁₁) j = projected (i.val : F₁₁) j := by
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
    projectedShort 34 transform i (Fin.castAdd 2 j) = 0 := by
  decide

private theorem tail : ∀ i j : Fin 2,
    projectedShort 34 transform i (Fin.natAdd 6 j) = if i = j then 1 else 0 := by
  decide

private def recover (r : Fin 462) : Fin 67 :=
  if r = 20 then 55 else
  if r = 35 then 56 else
  if r = 40 then 57 else
  if r = 45 then 58 else
  if r = 51 then 59 else
  if r = 54 then 60 else
  if r = 55 then 61 else
  if r = 211 then 62 else
  if r = 299 then 63 else
  if r = 344 then 64 else
  if r = 361 then 65 else
  if r = 365 then 66 else 0

private theorem block00 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 0 j)) = 0 →
      address (recover (rowSlot 0 j)) = (34,rowSlot 0 j) := by decide

private theorem block01 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 1 j)) = 0 →
      address (recover (rowSlot 1 j)) = (34,rowSlot 1 j) := by decide

private theorem block02 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 2 j)) = 0 →
      address (recover (rowSlot 2 j)) = (34,rowSlot 2 j) := by decide

private theorem block03 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 3 j)) = 0 →
      address (recover (rowSlot 3 j)) = (34,rowSlot 3 j) := by decide

private theorem block04 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 4 j)) = 0 →
      address (recover (rowSlot 4 j)) = (34,rowSlot 4 j) := by decide

private theorem block05 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 5 j)) = 0 →
      address (recover (rowSlot 5 j)) = (34,rowSlot 5 j) := by decide

private theorem block06 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 6 j)) = 0 →
      address (recover (rowSlot 6 j)) = (34,rowSlot 6 j) := by decide

private theorem block07 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 7 j)) = 0 →
      address (recover (rowSlot 7 j)) = (34,rowSlot 7 j) := by decide

private theorem block08 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 8 j)) = 0 →
      address (recover (rowSlot 8 j)) = (34,rowSlot 8 j) := by decide

private theorem block09 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 9 j)) = 0 →
      address (recover (rowSlot 9 j)) = (34,rowSlot 9 j) := by decide

private theorem block10 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 10 j)) = 0 →
      address (recover (rowSlot 10 j)) = (34,rowSlot 10 j) := by decide

private theorem block11 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 11 j)) = 0 →
      address (recover (rowSlot 11 j)) = (34,rowSlot 11 j) := by decide

private theorem block12 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 12 j)) = 0 →
      address (recover (rowSlot 12 j)) = (34,rowSlot 12 j) := by decide

private theorem block13 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 13 j)) = 0 →
      address (recover (rowSlot 13 j)) = (34,rowSlot 13 j) := by decide

private theorem block14 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 14 j)) = 0 →
      address (recover (rowSlot 14 j)) = (34,rowSlot 14 j) := by decide

private theorem block15 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 15 j)) = 0 →
      address (recover (rowSlot 15 j)) = (34,rowSlot 15 j) := by decide

private theorem block16 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 16 j)) = 0 →
      address (recover (rowSlot 16 j)) = (34,rowSlot 16 j) := by decide

private theorem block17 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 17 j)) = 0 →
      address (recover (rowSlot 17 j)) = (34,rowSlot 17 j) := by decide

private theorem block18 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 18 j)) = 0 →
      address (recover (rowSlot 18 j)) = (34,rowSlot 18 j) := by decide

private theorem block19 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 19 j)) = 0 →
      address (recover (rowSlot 19 j)) = (34,rowSlot 19 j) := by decide

private theorem block20 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 20 j)) = 0 →
      address (recover (rowSlot 20 j)) = (34,rowSlot 20 j) := by decide

private theorem block21 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 21 j)) = 0 →
      address (recover (rowSlot 21 j)) = (34,rowSlot 21 j) := by decide

private theorem block22 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 22 j)) = 0 →
      address (recover (rowSlot 22 j)) = (34,rowSlot 22 j) := by decide

private theorem block23 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 23 j)) = 0 →
      address (recover (rowSlot 23 j)) = (34,rowSlot 23 j) := by decide

private theorem block24 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 24 j)) = 0 →
      address (recover (rowSlot 24 j)) = (34,rowSlot 24 j) := by decide

private theorem block25 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 25 j)) = 0 →
      address (recover (rowSlot 25 j)) = (34,rowSlot 25 j) := by decide

private theorem block26 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 26 j)) = 0 →
      address (recover (rowSlot 26 j)) = (34,rowSlot 26 j) := by decide

private theorem block27 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 27 j)) = 0 →
      address (recover (rowSlot 27 j)) = (34,rowSlot 27 j) := by decide

private theorem block28 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 28 j)) = 0 →
      address (recover (rowSlot 28 j)) = (34,rowSlot 28 j) := by decide

private theorem block29 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 29 j)) = 0 →
      address (recover (rowSlot 29 j)) = (34,rowSlot 29 j) := by decide

private theorem block30 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 30 j)) = 0 →
      address (recover (rowSlot 30 j)) = (34,rowSlot 30 j) := by decide

private theorem block31 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 31 j)) = 0 →
      address (recover (rowSlot 31 j)) = (34,rowSlot 31 j) := by decide

private theorem block32 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 32 j)) = 0 →
      address (recover (rowSlot 32 j)) = (34,rowSlot 32 j) := by decide

private theorem block33 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 33 j)) = 0 →
      address (recover (rowSlot 33 j)) = (34,rowSlot 33 j) := by decide

private theorem block34 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 34 j)) = 0 →
      address (recover (rowSlot 34 j)) = (34,rowSlot 34 j) := by decide

private theorem block35 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 35 j)) = 0 →
      address (recover (rowSlot 35 j)) = (34,rowSlot 35 j) := by decide

private theorem block36 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 36 j)) = 0 →
      address (recover (rowSlot 36 j)) = (34,rowSlot 36 j) := by decide

private theorem block37 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 37 j)) = 0 →
      address (recover (rowSlot 37 j)) = (34,rowSlot 37 j) := by decide

private theorem block38 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 38 j)) = 0 →
      address (recover (rowSlot 38 j)) = (34,rowSlot 38 j) := by decide

private theorem block39 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 39 j)) = 0 →
      address (recover (rowSlot 39 j)) = (34,rowSlot 39 j) := by decide

private theorem block40 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 40 j)) = 0 →
      address (recover (rowSlot 40 j)) = (34,rowSlot 40 j) := by decide

private theorem block41 : ∀ j : Fin 11,
    detSix (smallBank projected (rowSlot 41 j)) = 0 →
      address (recover (rowSlot 41 j)) = (34,rowSlot 41 j) := by decide

private theorem exhaust : ∀ r, detSix (smallBank projected r) = 0 → Has 34 r := by
  have cover : ∀ r, detSix (smallBank projected r) = 0 →
      address (recover r) = (34,r) := by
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
    (hz : (bank (24530 : L₃) (rowExponents r) (columns 34)).det = 0) :
    Has 34 r :=
  reject_by_projection 34 transform projected long short tail exhaust r hz

end Split34

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
