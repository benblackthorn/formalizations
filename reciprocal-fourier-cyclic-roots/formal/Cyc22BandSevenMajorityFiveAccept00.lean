module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector00 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,12,4,0,24,12,-12,-24,0,-4,-12],
     ![0,0,-28,-24,-16,12,-12,16,24,28,0],
     ![0,24,12,16,0,16,-16,0,-16,-12,-24],
     ![0,-20,0,12,12,-4,4,-12,-12,0,20],
     ![0,-4,16,-4,4,-24,24,-4,4,-16,4],
     ![0,0,8,-12,-8,-16,16,8,12,-8,0],
     ![0,-12,-12,12,-16,4,-4,16,-12,12,12]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 0: signed shape 0, five-set 27. -/
theorem accept00 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 0) (B 0)).det = 0 := by
  have row : A 0 = ![0,1,2,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 0 = ![0,1,2,8,0,3,9] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector00
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector00 1) = 15 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
