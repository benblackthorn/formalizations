module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector08 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,-12,0,16,-28,-20,20,28,-16,0,12],
     ![0,-12,12,20,4,0,0,-4,-20,-12,12],
     ![0,0,8,-12,-8,-16,16,8,12,-8,0],
     ![0,28,-12,-12,4,12,-12,-4,12,12,-28],
     ![0,8,-12,0,16,8,-8,-16,0,12,-8],
     ![0,0,-4,-16,4,8,-8,-4,16,4,0],
     ![0,-12,8,4,8,8,-8,-8,-4,-8,12]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 8: signed shape 12, five-set 27. -/
theorem accept08 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 8) (B 8)).det = 0 := by
  have row : A 8 = ![0,1,2,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 8 = ![1,2,3,5,6,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector08
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector08 1) = 50 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
