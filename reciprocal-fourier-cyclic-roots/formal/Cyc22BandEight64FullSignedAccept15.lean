module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector15 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,44,22,0,-44,-44,22,-44,22,0,22],
     ![-44,22,0,0,0,0,22,0,0,0,0],
     ![22,0,-44,0,44,-22,0,0,0,22,-22],
     ![0,22,44,-44,44,22,0,-22,0,-44,-22],
     ![44,22,-44,22,-44,0,-44,22,0,0,22],
     ![-22,-44,22,22,-22,44,0,44,-44,0,0],
     ![0,-44,0,-44,22,0,0,0,22,22,22],
     ![0,-22,0,44,0,0,0,0,0,0,-22]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse15 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![66,48,0,19,35,1,48],
     ![26,62,45,40,59,47,7],
     ![57,5,9,2,22,38,35],
     ![31,3,61,32,13,57,47],
     ![24,42,12,43,49,35,56],
     ![32,29,20,8,6,52,2],
     ![33,12,54,57,17,38,6]]

/-- Joint address 15: signed shape 19, six-set 139. -/
theorem accept15 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 15) (B 15)).det = 0 ∧ 7 ≤ (bank ξ (A 15) (B 15)).rank := by
  have row : A 15 = ![0,2,3,4,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 15 = ![2,3,7,10,4,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector15 inverse15
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector15 2) = 39 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
