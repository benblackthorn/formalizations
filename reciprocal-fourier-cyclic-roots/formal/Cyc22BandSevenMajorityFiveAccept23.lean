module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector23 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,23,0,-16,6,9,-9,-6,16,0,-23],
     ![0,-4,5,-4,-7,-2,2,7,4,-5,4],
     ![0,-4,5,-4,-7,-2,2,7,4,-5,4],
     ![0,23,0,-16,6,9,-9,-6,16,0,-23],
     ![0,-11,-2,14,-9,-18,18,9,-14,2,11],
     ![0,14,-4,-9,0,2,-2,0,9,4,-14],
     ![0,14,-4,-9,0,2,-2,0,9,4,-14]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 23: signed shape 34, five-set 275. -/
theorem accept23 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 23) (B 23)).det = 0 := by
  have row : A 23 = ![1,3,4,7,8,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 23 = ![1,2,9,10,0,4,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector23
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector23 1) = 36 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
