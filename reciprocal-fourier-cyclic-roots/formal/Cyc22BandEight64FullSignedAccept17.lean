module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector17 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,44,0,0,0,0,0,-44,44,0,0],
     ![-44,0,-44,-44,0,44,44,0,44,44,-44],
     ![-44,0,-44,0,0,0,44,0,44,0,0],
     ![-44,-44,-44,44,0,-44,44,44,44,-44,44],
     ![0,0,0,88,0,-88,0,0,0,0,0],
     ![0,0,-44,44,0,-44,44,0,0,0,0],
     ![-44,0,0,44,0,-44,0,0,44,44,-44],
     ![-44,44,44,0,0,0,-44,-44,44,44,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse17 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![59,35,48,2,50,6,0],
     ![8,19,5,3,64,29,56],
     ![14,40,7,31,50,30,12],
     ![7,65,66,57,49,41,14],
     ![33,49,17,21,52,12,34],
     ![20,55,2,36,12,51,17],
     ![19,14,36,16,3,56,58]]

/-- Joint address 17: signed shape 19, six-set 305. -/
theorem accept17 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 17) (B 17)).det = 0 ∧ 7 ≤ (bank ξ (A 17) (B 17)).rank := by
  have row : A 17 = ![1,2,4,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 17 = ![2,3,7,10,4,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector17 inverse17
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector17 2) = 40 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
