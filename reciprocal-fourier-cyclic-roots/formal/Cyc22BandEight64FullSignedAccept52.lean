module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector52 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![44,-88,0,44,44,-44,0,44,-44,-44,44],
     ![44,-44,0,0,0,-44,0,88,-44,0,0],
     ![44,-44,0,44,0,-44,-44,44,-44,0,44],
     ![0,44,0,-44,0,0,0,-44,0,44,0],
     ![44,44,-44,-44,44,0,-44,44,44,0,-88],
     ![0,0,44,0,-44,0,0,0,-44,0,44],
     ![44,44,0,-44,44,-44,-44,0,44,0,-44],
     ![44,0,0,-44,88,0,-44,0,0,0,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse52 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![23,52,8,53,32,36,65],
     ![13,11,12,46,52,66,1],
     ![44,2,57,51,47,11,56],
     ![35,18,15,9,24,12,21],
     ![32,26,53,29,61,16,51],
     ![58,12,44,59,28,14,53],
     ![18,56,6,50,4,59,8]]

/-- Joint address 52: signed shape 31, six-set 344. -/
theorem accept52 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 52) (B 52)).det = 0 ∧ 7 ≤ (bank ξ (A 52) (B 52)).rank := by
  have row : A 52 = ![1,3,5,6,7,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 52 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector52 inverse52
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector52 2) = 48 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
