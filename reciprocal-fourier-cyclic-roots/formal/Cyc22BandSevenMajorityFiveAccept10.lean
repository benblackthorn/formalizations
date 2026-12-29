module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector10 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,4,24,-12,0,-12,12,0,12,-24,-4],
     ![0,28,16,12,-24,0,0,24,-12,-16,-28],
     ![0,-12,0,16,16,24,-24,-16,-16,0,12],
     ![0,0,0,0,0,0,0,0,0,0,0],
     ![0,12,0,-16,-16,-24,24,16,16,0,-12],
     ![0,-28,-16,-12,24,0,0,-24,12,16,28],
     ![0,-4,-24,12,0,12,-12,0,-12,24,4]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 10: signed shape 14, five-set 47. -/
theorem accept10 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 10) (B 10)).det = 0 := by
  have row : A 10 = ![0,1,3,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 10 = ![1,3,8,10,0,5,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector10
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector10 1) = 21 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
