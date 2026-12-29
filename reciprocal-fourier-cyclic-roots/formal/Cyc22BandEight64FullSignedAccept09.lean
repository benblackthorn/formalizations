module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector09 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,0,0,-44,-88,88,44,-44,-44,88,44],
     ![0,44,0,44,44,44,-44,0,-88,-44,0],
     ![0,44,0,44,44,44,-44,0,-88,-44,0],
     ![-44,0,0,-44,-88,88,44,-44,-44,88,44],
     ![88,0,-44,88,44,0,-44,0,0,-88,-44],
     ![0,0,0,0,0,0,0,0,0,0,0],
     ![0,0,44,0,0,44,44,-88,-44,0,0],
     ![0,0,44,0,0,44,44,-88,-44,0,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse09 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![31,8,29,1,19,58,30],
     ![26,26,44,20,30,30,49],
     ![13,29,13,12,41,2,39],
     ![11,2,1,11,49,15,58],
     ![12,59,5,47,66,65,57],
     ![17,23,26,20,2,19,2],
     ![0,13,49,62,16,15,58]]

/-- Joint address 9: signed shape 12, six-set 339. -/
theorem accept09 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 9) (B 9)).det = 0 ∧ 7 ≤ (bank ξ (A 9) (B 9)).rank := by
  have row : A 9 = ![1,3,4,7,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 9 = ![1,2,9,10,0,1,4,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector09 inverse09
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector09 2) = 13 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
