module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector56 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-22,-66,44,22,-22,-44,88,-22,-66,22,66],
     ![-22,-22,22,22,-22,-22,44,-22,-22,22,22],
     ![0,-22,-44,66,-22,0,0,22,-44,0,44],
     ![44,0,-44,-22,88,-22,-44,0,44,-22,-22],
     ![44,-22,-22,44,0,-44,-22,88,-22,-44,0],
     ![0,44,0,-44,22,0,0,-22,66,-44,-22],
     ![-22,22,22,-22,-22,44,-22,-22,22,22,-22],
     ![-22,66,22,-66,-22,88,-44,-22,22,44,-66]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse56 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![20,16,14,62,56,13,22],
     ![35,44,54,30,34,32,61],
     ![45,30,33,14,27,53,6],
     ![50,25,36,28,24,55,22],
     ![50,5,6,33,19,42,31],
     ![44,47,55,56,32,2,14],
     ![25,34,3,45,9,4,45]]

/-- Joint address 56: signed shape 34, six-set 35. -/
theorem accept56 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 56) (B 56)).det = 0 ∧ 7 ≤ (bank ξ (A 56) (B 56)).rank := by
  have row : A 56 = ![0,1,2,4,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 56 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector56 inverse56
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector56 2) = 12 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
