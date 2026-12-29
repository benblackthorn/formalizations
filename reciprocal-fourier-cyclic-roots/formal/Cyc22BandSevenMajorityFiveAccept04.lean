module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector04 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,-12,-28,-8,0,-8,8,0,8,28,12],
     ![0,-20,8,0,4,24,-24,-4,0,-8,20],
     ![0,16,-32,12,-4,-12,12,4,-12,32,-16],
     ![0,12,0,-16,-16,-24,24,16,16,0,-12],
     ![0,-8,24,4,16,12,-12,-16,-4,-24,8],
     ![0,12,16,4,12,-12,12,-12,-4,-16,-12],
     ![0,0,12,4,-12,20,-20,12,-4,-12,0]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 4: signed shape 4, five-set 27. -/
theorem accept04 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 4) (B 4)).det = 0 := by
  have row : A 4 = ![0,1,2,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 4 = ![0,1,4,6,0,5,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector04
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector04 1) = 58 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
