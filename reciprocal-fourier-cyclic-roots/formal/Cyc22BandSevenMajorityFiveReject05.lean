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

namespace Split05

private def transform : ProjectionMatrix :=
  Matrix.of
   ![![14400,21600,2970,2587,26469,14583,7683],
     ![14292,21626,13754,10693,22622,18693,18708],
     ![22601,3237,17830,28855,2023,16780,29062],
     ![25401,27509,26249,14624,17776,17887,21039],
     ![19055,20431,2637,7182,12116,19792,9078],
     ![12531,2262,10029,28329,25989,17437,23811],
     ![12109,23723,16822,28118,13393,15216,11007]]

private def projected : ProjectionRows :=
  fun x => (![![1,0,0,0,0],
            ![0,1,0,0,0],
            ![0,0,1,0,0],
            ![0,0,0,1,0],
            ![0,0,0,0,1],
            ![11026,13581,20354,13276,12186],
            ![27700,10267,10205,14733,20393],
            ![5484,28720,3702,25667,23824],
            ![8228,28524,23358,3827,3822],
            ![8690,7721,4138,29751,8070],
            ![6980,28398,1009,1396,12184]] : Fin 11 → Fin 5 → L₃) ⟨x.val,x.val_lt⟩

private theorem long0 : ∀ j, projectedLong 5 transform 0 j = projected 0 j := by decide
private theorem long1 : ∀ j, projectedLong 5 transform 1 j = projected 1 j := by decide
private theorem long2 : ∀ j, projectedLong 5 transform 2 j = projected 2 j := by decide
private theorem long3 : ∀ j, projectedLong 5 transform 3 j = projected 3 j := by decide
private theorem long4 : ∀ j, projectedLong 5 transform 4 j = projected 4 j := by decide
private theorem long5 : ∀ j, projectedLong 5 transform 5 j = projected 5 j := by decide
private theorem long6 : ∀ j, projectedLong 5 transform 6 j = projected 6 j := by decide
private theorem long7 : ∀ j, projectedLong 5 transform 7 j = projected 7 j := by decide
private theorem long8 : ∀ j, projectedLong 5 transform 8 j = projected 8 j := by decide
private theorem long9 : ∀ j, projectedLong 5 transform 9 j = projected 9 j := by decide
private theorem long10 : ∀ j, projectedLong 5 transform 10 j = projected 10 j := by decide

private theorem long : ∀ x j, projectedLong 5 transform x j = projected x j := by
  intro x
  have all (i : Fin 11) : ∀ j,
      projectedLong 5 transform (i.val : F₁₁) j = projected (i.val : F₁₁) j := by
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
    projectedShort 5 transform i (Fin.castAdd 2 j) = 0 := by
  decide

private theorem tail : ∀ i j : Fin 2,
    projectedShort 5 transform i (Fin.natAdd 5 j) = if i = j then 1 else 0 := by
  decide

private theorem block00 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 0 j)) = 0 →
      address 0 = (5,rowSlot 0 j) := by decide

private theorem block01 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 1 j)) = 0 →
      address 0 = (5,rowSlot 1 j) := by decide

private theorem block02 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 2 j)) = 0 →
      address 0 = (5,rowSlot 2 j) := by decide

private theorem block03 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 3 j)) = 0 →
      address 0 = (5,rowSlot 3 j) := by decide

private theorem block04 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 4 j)) = 0 →
      address 0 = (5,rowSlot 4 j) := by decide

private theorem block05 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 5 j)) = 0 →
      address 0 = (5,rowSlot 5 j) := by decide

private theorem block06 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 6 j)) = 0 →
      address 0 = (5,rowSlot 6 j) := by decide

private theorem block07 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 7 j)) = 0 →
      address 0 = (5,rowSlot 7 j) := by decide

private theorem block08 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 8 j)) = 0 →
      address 0 = (5,rowSlot 8 j) := by decide

private theorem block09 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 9 j)) = 0 →
      address 0 = (5,rowSlot 9 j) := by decide

private theorem block10 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 10 j)) = 0 →
      address 0 = (5,rowSlot 10 j) := by decide

private theorem block11 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 11 j)) = 0 →
      address 0 = (5,rowSlot 11 j) := by decide

private theorem block12 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 12 j)) = 0 →
      address 0 = (5,rowSlot 12 j) := by decide

private theorem block13 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 13 j)) = 0 →
      address 0 = (5,rowSlot 13 j) := by decide

private theorem block14 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 14 j)) = 0 →
      address 0 = (5,rowSlot 14 j) := by decide

private theorem block15 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 15 j)) = 0 →
      address 0 = (5,rowSlot 15 j) := by decide

private theorem block16 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 16 j)) = 0 →
      address 0 = (5,rowSlot 16 j) := by decide

private theorem block17 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 17 j)) = 0 →
      address 0 = (5,rowSlot 17 j) := by decide

private theorem block18 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 18 j)) = 0 →
      address 0 = (5,rowSlot 18 j) := by decide

private theorem block19 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 19 j)) = 0 →
      address 0 = (5,rowSlot 19 j) := by decide

private theorem block20 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 20 j)) = 0 →
      address 0 = (5,rowSlot 20 j) := by decide

private theorem block21 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 21 j)) = 0 →
      address 0 = (5,rowSlot 21 j) := by decide

private theorem block22 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 22 j)) = 0 →
      address 0 = (5,rowSlot 22 j) := by decide

private theorem block23 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 23 j)) = 0 →
      address 0 = (5,rowSlot 23 j) := by decide

private theorem block24 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 24 j)) = 0 →
      address 0 = (5,rowSlot 24 j) := by decide

private theorem block25 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 25 j)) = 0 →
      address 0 = (5,rowSlot 25 j) := by decide

private theorem block26 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 26 j)) = 0 →
      address 0 = (5,rowSlot 26 j) := by decide

private theorem block27 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 27 j)) = 0 →
      address 0 = (5,rowSlot 27 j) := by decide

private theorem block28 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 28 j)) = 0 →
      address 0 = (5,rowSlot 28 j) := by decide

private theorem block29 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 29 j)) = 0 →
      address 0 = (5,rowSlot 29 j) := by decide

private theorem block30 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 30 j)) = 0 →
      address 0 = (5,rowSlot 30 j) := by decide

private theorem block31 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 31 j)) = 0 →
      address 0 = (5,rowSlot 31 j) := by decide

private theorem block32 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 32 j)) = 0 →
      address 0 = (5,rowSlot 32 j) := by decide

private theorem block33 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 33 j)) = 0 →
      address 0 = (5,rowSlot 33 j) := by decide

private theorem block34 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 34 j)) = 0 →
      address 0 = (5,rowSlot 34 j) := by decide

private theorem block35 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 35 j)) = 0 →
      address 0 = (5,rowSlot 35 j) := by decide

private theorem block36 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 36 j)) = 0 →
      address 0 = (5,rowSlot 36 j) := by decide

private theorem block37 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 37 j)) = 0 →
      address 0 = (5,rowSlot 37 j) := by decide

private theorem block38 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 38 j)) = 0 →
      address 0 = (5,rowSlot 38 j) := by decide

private theorem block39 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 39 j)) = 0 →
      address 0 = (5,rowSlot 39 j) := by decide

private theorem block40 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 40 j)) = 0 →
      address 0 = (5,rowSlot 40 j) := by decide

private theorem block41 : ∀ j : Fin 11,
    detFive (smallBank projected (rowSlot 41 j)) = 0 →
      address 0 = (5,rowSlot 41 j) := by decide

private theorem exhaust : ∀ r, detFive (smallBank projected r) = 0 → Has 5 r := by
  have cover : ∀ r, detFive (smallBank projected r) = 0 →
      address 0 = (5,r) := by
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
  exact fun r hz => ⟨0,cover r hz⟩

theorem certified_address (r : Fin 462)
    (hz : (bank (24530 : L₃) (rowExponents r) (columns 5)).det = 0) :
    Has 5 r :=
  reject_by_projection 5 transform projected long short tail exhaust r hz

end Split05

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
