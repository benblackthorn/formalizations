module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector04 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-66,-22,66,0,22,0,0,0,0,0,0],
     ![-22,44,-22,-22,-22,-44,0,44,44,0,0],
     ![44,0,-22,44,-22,-22,44,0,0,-44,-22],
     ![0,22,-44,22,44,0,-22,44,-22,0,-44],
     ![22,-44,-22,0,0,-22,0,-44,44,44,22],
     ![-22,0,44,-22,-44,44,0,-22,0,-22,44],
     ![44,22,0,-22,-44,44,-44,-22,0,22,0],
     ![0,-22,0,0,66,0,22,0,-66,0,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse04 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![62,25,37,2,18,2,8],
     ![43,29,23,62,20,19,24],
     ![51,22,34,37,60,28,42],
     ![49,14,8,54,43,7,26],
     ![29,32,38,21,20,16,57],
     ![57,1,0,4,61,27,29],
     ![45,11,61,21,46,35,15]]

/-- Joint address 4: signed shape 10, six-set 139. -/
theorem accept04 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 4) (B 4)).det = 0 ∧ 7 ≤ (bank ξ (A 4) (B 4)).rank := by
  have row : A 4 = ![0,2,3,4,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 4 = ![1,2,3,5,0,4,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector04 inverse04
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector04 2) = 38 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
