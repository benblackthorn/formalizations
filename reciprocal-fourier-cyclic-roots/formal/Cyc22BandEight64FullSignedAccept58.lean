module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector58 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-22,44,0,-44,-22,88,-22,-44,22,0,0],
     ![-44,0,44,-22,0,22,-44,0,22,22,0],
     ![44,-22,22,-66,44,22,-22,0,0,0,-22],
     ![22,-22,-44,66,0,-22,-22,22,22,-44,22],
     ![22,22,-44,22,22,-22,-22,0,66,-44,-22],
     ![44,-22,0,0,0,-22,22,44,-66,22,-22],
     ![-44,0,22,22,0,-44,22,0,-22,44,0],
     ![-22,0,0,22,-44,-22,88,-22,-44,0,44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse58 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![47,31,14,6,17,8,59],
     ![53,54,54,15,8,51,41],
     ![56,51,33,16,26,46,31],
     ![62,54,36,18,29,23,31],
     ![52,21,6,9,31,59,66],
     ![40,15,55,37,8,35,11],
     ![26,42,3,33,15,46,29]]

/-- Joint address 58: signed shape 34, six-set 45. -/
theorem accept58 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 58) (B 58)).det = 0 ∧ 7 ≤ (bank ξ (A 58) (B 58)).rank := by
  have row : A 58 = ![0,1,2,5,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 58 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector58 inverse58
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector58 2) = 12 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
