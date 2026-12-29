module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector46 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-22,-44,44,-22,22,66,-22,22,22,-66,0],
     ![44,0,22,-44,-44,-22,-66,0,44,0,66],
     ![-22,-22,44,0,22,66,-22,0,0,-66,0],
     ![0,22,0,22,0,-22,22,-22,-22,22,-22],
     ![-22,0,-66,22,22,-22,66,22,-22,44,-44],
     ![0,-22,22,-22,-22,22,-22,0,22,0,22],
     ![-22,0,-66,0,0,-22,66,22,0,44,-22],
     ![44,66,0,44,0,-66,-22,-44,-44,22,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse46 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![48,64,13,21,22,2,32],
     ![16,2,53,38,25,10,57],
     ![36,62,34,32,37,19,48],
     ![51,61,47,51,25,14,19],
     ![38,41,42,53,27,45,22],
     ![31,36,27,49,58,28,39],
     ![49,2,52,24,7,16,51]]

/-- Joint address 46: signed shape 31, six-set 35. -/
theorem accept46 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 46) (B 46)).det = 0 ∧ 7 ≤ (bank ξ (A 46) (B 46)).rank := by
  have row : A 46 = ![0,1,2,4,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 46 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector46 inverse46
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector46 2) = 19 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
