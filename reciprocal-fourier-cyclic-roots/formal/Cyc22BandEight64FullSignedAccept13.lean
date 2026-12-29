module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector13 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,0,0,0,0,0,0,0,0,0,0],
     ![-44,0,88,-44,-88,0,0,-44,0,44,88],
     ![44,0,0,0,0,-44,-88,44,44,0,0],
     ![44,0,0,0,0,-44,-88,44,44,0,0],
     ![0,44,0,0,-44,-88,0,-44,44,44,44],
     ![0,0,-44,44,88,-44,-44,44,88,-88,-44],
     ![0,0,-44,44,88,-44,-44,44,88,-88,-44],
     ![0,44,0,0,-44,-88,0,-44,44,44,44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse13 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![18,33,63,65,38,3,22],
     ![47,16,61,64,46,58,22],
     ![15,9,5,36,65,17,18],
     ![28,64,32,14,60,62,42],
     ![65,9,15,28,20,2,3],
     ![52,40,46,9,30,10,50],
     ![58,32,0,12,0,35,41]]

/-- Joint address 13: signed shape 18, six-set 339. -/
theorem accept13 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 13) (B 13)).det = 0 ∧ 7 ≤ (bank ξ (A 13) (B 13)).rank := by
  have row : A 13 = ![1,3,4,7,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 13 = ![2,3,7,10,1,2,4,5] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector13 inverse13
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector13 2) = 56 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
