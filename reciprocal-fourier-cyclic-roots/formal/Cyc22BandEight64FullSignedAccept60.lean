module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector60 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![22,-66,-22,66,22,-88,44,22,-22,-44,66],
     ![22,-22,-22,22,22,-44,22,22,-22,-22,22],
     ![0,-44,0,44,-22,0,0,22,-66,44,22],
     ![-44,22,22,-44,0,44,22,-88,22,44,0],
     ![-44,0,44,22,-88,22,44,0,-44,22,22],
     ![0,22,44,-66,22,0,0,-22,44,0,-44],
     ![22,22,-22,-22,22,22,-44,22,22,-22,-22],
     ![22,66,-44,-22,22,44,-88,22,66,-22,-66]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse60 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![19,30,35,26,46,66,54],
     ![12,31,1,6,5,45,60],
     ![57,63,49,44,13,20,24],
     ![57,61,23,12,27,19,66],
     ![40,11,15,8,53,36,16],
     ![64,35,37,39,31,14,44],
     ![20,37,41,66,26,1,4]]

/-- Joint address 60: signed shape 34, six-set 54. -/
theorem accept60 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 60) (B 60)).det = 0 ∧ 7 ≤ (bank ξ (A 60) (B 60)).rank := by
  have row : A 60 = ![0,1,2,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 60 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector60 inverse60
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector60 2) = 45 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
