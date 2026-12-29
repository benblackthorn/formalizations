module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector65 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,-44,0,0,-44,44,44,44,44,0,-44],
     ![0,-44,-44,0,0,44,0,0,0,44,0],
     ![44,44,88,44,-44,-44,-44,-44,-44,0,0],
     ![-44,-88,-44,0,0,44,44,44,44,0,0],
     ![-44,0,0,44,44,44,44,0,0,-44,-88],
     ![44,0,0,-44,-44,-44,-44,-44,44,88,44],
     ![0,0,44,0,0,0,44,0,0,-44,-44],
     ![-44,-44,0,44,44,44,44,-44,0,0,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse65 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![42,33,53,59,35,15,27],
     ![31,22,13,17,23,13,40],
     ![56,6,34,29,35,45,64],
     ![59,0,25,51,65,16,11],
     ![32,6,48,28,10,61,0],
     ![13,57,34,51,25,40,36],
     ![65,6,18,7,1,5,25]]

/-- Joint address 65: signed shape 34, six-set 361. -/
theorem accept65 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 65) (B 65)).det = 0 ∧ 7 ≤ (bank ξ (A 65) (B 65)).rank := by
  have row : A 65 = ![1,4,5,6,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 65 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector65 inverse65
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector65 2) = 55 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
