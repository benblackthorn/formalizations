module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector49 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![22,0,66,-22,-22,22,-66,-22,22,-44,44],
     ![-44,-66,0,-44,0,66,22,44,44,-22,0],
     ![22,0,66,0,0,22,-66,-22,0,-44,22],
     ![0,22,-22,22,22,-22,22,0,-22,0,-22],
     ![22,44,-44,22,-22,-66,22,-22,-22,66,0],
     ![0,-22,0,-22,0,22,-22,22,22,-22,22],
     ![22,22,-44,0,-22,-66,22,0,0,66,0],
     ![-44,0,-22,44,44,22,66,0,-44,0,-66]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse49 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![57,24,63,66,25,26,8],
     ![63,9,61,5,63,46,21],
     ![8,45,5,26,50,56,11],
     ![32,4,1,23,41,8,25],
     ![31,20,18,18,47,4,63],
     ![60,56,2,60,23,16,51],
     ![18,43,51,3,19,45,22]]

/-- Joint address 49: signed shape 31, six-set 54. -/
theorem accept49 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 49) (B 49)).det = 0 ∧ 7 ≤ (bank ξ (A 49) (B 49)).rank := by
  have row : A 49 = ![0,1,2,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 49 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector49 inverse49
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector49 2) = 22 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
