module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector55 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![44,44,-44,-22,22,0,-22,44,0,-22,-44],
     ![22,0,-22,44,0,-22,-22,0,44,0,-44],
     ![0,44,0,-22,-22,0,44,-22,22,-22,-22],
     ![-66,22,66,-22,-44,0,22,22,-44,44,0],
     ![-66,0,44,-44,22,22,0,-44,-22,66,22],
     ![0,-22,-22,22,-22,44,0,-22,-22,0,44],
     ![22,-44,0,44,0,-22,-22,0,44,-22,0],
     ![44,-44,-22,0,44,-22,0,22,-22,-44,44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse55 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![37,60,22,62,10,9,4],
     ![24,51,37,30,48,7,49],
     ![42,38,4,14,43,34,21],
     ![65,52,47,28,11,16,14],
     ![19,43,19,33,28,2,52],
     ![39,38,29,56,14,15,39],
     ![43,53,43,45,47,51,22]]

/-- Joint address 55: signed shape 34, six-set 20. -/
theorem accept55 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 55) (B 55)).det = 0 ∧ 7 ≤ (bank ξ (A 55) (B 55)).rank := by
  have row : A 55 = ![0,1,2,3,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 55 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector55 inverse55
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector55 2) = 32 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
