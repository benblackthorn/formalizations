module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector08 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,0,0,44,-44,0,0,-44,0,44,0],
     ![0,0,0,0,0,0,0,0,0,0,0],
     ![-44,-44,44,0,0,0,44,-44,0,44,0],
     ![0,0,0,44,-44,0,0,-44,0,44,0],
     ![0,-44,-44,44,44,0,0,0,44,0,-44],
     ![0,-44,-44,44,44,0,0,0,44,0,-44],
     ![0,0,-44,44,-44,44,44,0,0,0,-44],
     ![0,0,-44,44,-44,44,44,0,0,0,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse08 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![12,62,55,16,27,48,39],
     ![11,19,59,33,40,35,48],
     ![14,60,10,9,64,51,54],
     ![51,35,66,25,32,49,37],
     ![30,56,38,45,24,13,65],
     ![62,38,28,40,3,52,59],
     ![25,41,24,62,53,33,31]]

/-- Joint address 8: signed shape 11, six-set 339. -/
theorem accept08 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 8) (B 8)).det = 0 ∧ 7 ≤ (bank ξ (A 8) (B 8)).rank := by
  have row : A 8 = ![1,3,4,7,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 8 = ![1,2,3,5,2,4,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector08 inverse08
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector08 2) = 10 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
