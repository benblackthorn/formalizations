module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector53 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,0,0,0,-44,-44,88,44,-44,44,0],
     ![-44,0,44,0,44,0,0,0,-88,0,44],
     ![0,44,44,0,-44,-88,0,0,-44,44,44],
     ![44,44,44,-44,0,0,-88,0,0,-44,44],
     ![-44,0,44,-44,44,88,-44,-44,0,0,0],
     ![44,44,-44,0,0,-88,0,0,-44,44,44],
     ![0,44,44,-44,0,0,-88,-44,0,44,44],
     ![-44,44,0,-88,0,0,0,44,0,44,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse53 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![65,26,4,32,41,65,36],
     ![9,39,6,48,32,9,58],
     ![25,1,62,27,19,25,42],
     ![8,6,8,56,23,46,54],
     ![12,32,23,39,28,66,1],
     ![15,45,13,47,14,21,46],
     ![2,34,49,58,58,32,35]]

/-- Joint address 53: signed shape 31, six-set 361. -/
theorem accept53 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 53) (B 53)).det = 0 ∧ 7 ≤ (bank ξ (A 53) (B 53)).rank := by
  have row : A 53 = ![1,4,5,6,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 53 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector53 inverse53
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector53 2) = 46 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
