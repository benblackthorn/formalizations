module

public import Cyc22BandSevenMajorityFiveCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open BandEight.NoHole64 (packetRead)

private def vector27 (j : Fin 7) (t : ZMod 11) : ℤ :=
  (![![0,-8,-2,10,-2,-2,2,2,-10,2,8],
     ![0,-4,0,-2,-2,8,-8,2,2,0,4],
     ![0,-4,0,-2,-2,8,-8,2,2,0,4],
     ![0,-8,-2,10,-2,-2,2,2,-10,2,8],
     ![0,10,-10,-2,4,0,0,-4,2,10,-10],
     ![0,-4,-4,4,2,-6,6,-2,-4,4,4],
     ![0,-4,-4,4,2,-6,6,-2,-4,4,4]] : Fin 7 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Joint address 27: signed shape 34, five-set 318. -/
theorem accept27 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 27) (B 27)).det = 0 := by
  have row : A 27 = ![1,4,7,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 27 = ![1,2,9,10,0,4,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector27
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector27 1) = 45 := by decide
    rw [h]
    decide

/-- Joint address 29: signed shape 34, five-set 423. -/
theorem accept29 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 29) (B 29)).det = 0 := by
  have row : A 29 = ![3,4,7,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 29 = ![1,2,9,10,0,4,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector27
  · intro i
    fin_cases i <;> decide
  · have h : packetRead (9 : ZMod 67) (vector27 1) = 45 := by decide
    rw [h]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
