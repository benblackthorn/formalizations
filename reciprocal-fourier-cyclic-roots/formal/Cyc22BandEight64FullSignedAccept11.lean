module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector11 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,-44,0,-44,0,44,0,0,0,44,44],
     ![-44,0,0,-44,0,0,0,44,44,-44,44],
     ![-44,0,0,-44,0,0,0,44,44,-44,44],
     ![-44,-44,0,-44,0,44,0,0,0,44,44],
     ![44,-44,-44,0,44,0,-44,44,0,0,0],
     ![0,0,0,0,0,0,0,0,0,0,0],
     ![0,0,0,0,44,0,-44,0,0,-44,44],
     ![0,0,0,0,44,0,-44,0,0,-44,44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse11 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![11,3,61,28,33,44,25],
     ![45,39,56,29,34,5,64],
     ![19,8,51,30,42,40,43],
     ![21,55,44,16,27,3,25],
     ![30,62,47,10,55,2,1],
     ![64,51,57,4,12,1,53],
     ![5,48,45,10,55,39,57]]

/-- Joint address 11: signed shape 16, six-set 339. -/
theorem accept11 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 11) (B 11)).det = 0 ∧ 7 ≤ (bank ξ (A 11) (B 11)).rank := by
  have row : A 11 = ![1,3,4,7,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 11 = ![1,5,6,10,0,1,2,9] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector11 inverse11
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector11 2) = 25 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
