module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector12 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,0,0,0,0,0,44,0,0,-44,0],
     ![-44,-44,0,44,44,-44,0,-44,44,0,44],
     ![0,0,0,0,0,0,44,0,0,-44,0],
     ![0,-44,0,44,0,0,-44,0,0,44,0],
     ![0,-44,0,44,0,0,-44,0,0,44,0],
     ![-44,-44,0,44,44,0,0,0,0,0,0],
     ![0,0,0,0,0,-44,0,-44,44,0,44],
     ![0,0,0,0,0,44,0,44,-44,0,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse12 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![28,15,45,19,22,9,53],
     ![5,34,35,52,14,20,53],
     ![16,63,55,53,42,30,65],
     ![10,50,20,46,60,2,49],
     ![3,9,43,1,23,32,47],
     ![43,2,58,48,18,4,31],
     ![46,33,66,7,8,43,50]]

/-- Joint address 12: signed shape 17, six-set 359. -/
theorem accept12 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 12) (B 12)).det = 0 ∧ 7 ≤ (bank ξ (A 12) (B 12)).rank := by
  have row : A 12 = ![1,4,5,6,7,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 12 = ![1,6,7,8,0,2,4,6] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector12 inverse12
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector12 2) = 18 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
