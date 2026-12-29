module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector10 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,0,0,0,0,0,-44,-44,0,44,44],
     ![0,-44,0,0,44,0,0,-44,0,44,0],
     ![44,0,44,-44,0,-44,0,0,0,0,0],
     ![-44,0,-44,44,0,44,0,0,0,0,0],
     ![0,44,0,0,-44,0,0,0,0,0,0],
     ![0,-44,0,0,44,0,0,-44,0,44,0],
     ![0,44,0,0,-44,0,0,0,0,0,0],
     ![-44,0,-44,44,0,44,-44,-44,0,44,44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse10 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![62,46,53,49,2,28,29],
     ![36,27,18,4,63,51,57],
     ![20,27,18,4,19,35,13],
     ![1,40,16,4,31,11,52],
     ![54,11,47,24,52,35,7],
     ![28,16,56,55,11,64,25],
     ![0,23,25,52,49,39,55]]

/-- Joint address 10: signed shape 14, six-set 359. -/
theorem accept10 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 10) (B 10)).det = 0 ∧ 7 ≤ (bank ξ (A 10) (B 10)).rank := by
  have row : A 10 = ![1,4,5,6,7,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 10 = ![1,3,8,10,2,6,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector10 inverse10
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector10 2) = 44 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
