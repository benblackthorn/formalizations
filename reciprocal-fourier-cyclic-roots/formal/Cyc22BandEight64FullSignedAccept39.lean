module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector39 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![44,44,0,-44,0,0,0,-44,0,44,-44],
     ![-44,-88,44,88,44,-88,-44,0,44,88,-44],
     ![-44,-88,44,88,44,-88,-44,0,44,88,-44],
     ![44,44,0,-44,0,0,0,-44,0,44,-44],
     ![44,44,-44,-88,0,88,88,0,-44,-44,-44],
     ![0,0,0,0,0,0,0,0,0,0,0],
     ![-44,-44,44,0,44,0,-44,0,44,44,-44],
     ![-44,-44,44,0,44,0,-44,0,44,44,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse39 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![17,38,19,37,18,14,48],
     ![57,36,18,28,6,33,45],
     ![45,14,7,63,15,58,19],
     ![14,29,6,41,10,26,6],
     ![5,41,63,44,27,7,39],
     ![9,50,3,46,32,53,20],
     ![52,8,12,14,51,50,20]]

/-- Joint address 39: signed shape 27, six-set 339. -/
theorem accept39 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 39) (B 39)).det = 0 ∧ 7 ≤ (bank ξ (A 39) (B 39)).rank := by
  have row : A 39 = ![1,3,4,7,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 39 = ![3,4,7,8,0,1,5,6] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector39 inverse39
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector39 2) = 6 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
