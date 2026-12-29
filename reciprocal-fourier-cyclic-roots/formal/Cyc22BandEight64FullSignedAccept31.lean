module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector31 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-44,-22,22,-22,22,44,0,-66,0,66],
     ![22,-22,0,0,0,0,22,-22,-44,0,44],
     ![0,22,-44,0,0,44,-22,0,0,0,0],
     ![-44,-22,44,66,-66,-44,22,44,-22,0,22],
     ![0,44,22,-22,22,-22,-44,0,66,0,-66],
     ![44,22,-44,-66,66,44,-22,-44,22,0,-22],
     ![0,-22,44,0,0,-44,22,0,0,0,0],
     ![-22,22,0,0,0,0,-22,22,44,0,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse31 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![24,38,53,27,42,40,10],
     ![39,57,37,39,64,59,43],
     ![18,66,15,27,3,28,34],
     ![65,11,12,44,34,18,13],
     ![9,20,37,10,31,27,13],
     ![35,61,23,57,64,55,51],
     ![12,15,24,64,30,41,37]]

/-- Joint address 31: signed shape 26, six-set 54. -/
theorem accept31 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 31) (B 31)).det = 0 ∧ 7 ≤ (bank ξ (A 31) (B 31)).rank := by
  have row : A 31 = ![0,1,2,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 31 = ![3,4,6,9,0,5,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector31 inverse31
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector31 2) = 13 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
