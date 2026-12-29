module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector24 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,10,-8,-16,24,18,-18,-24,16,8,-10],
     ![0,-8,-10,0,6,-8,8,-6,0,10,8],
     ![0,-8,-10,0,6,-8,8,-6,0,10,8],
     ![0,10,-8,-16,24,18,-18,-24,16,8,-10],
     ![0,-26,8,8,-10,-8,8,10,-8,-8,26],
     ![0,0,-8,-10,8,16,-16,-8,10,8,0],
     ![0,0,-8,-10,8,16,-16,-8,10,8,0]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 24: signed shape 34, five-set 277. -/
theorem accept24 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 24) (B 24)).det = 0 := by
  have row : A 24 = ![1,3,4,7,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 24 = ![1,2,9,10,0,4,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector24
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector24 1) = 13 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
