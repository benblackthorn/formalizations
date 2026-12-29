module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector48 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,0,66,-22,22,0,-44,0,-22,-44,44],
     ![-22,-66,-22,-44,-22,22,22,44,66,0,22],
     ![0,22,66,22,22,22,-44,-22,-44,-66,22],
     ![22,0,0,44,0,0,22,-44,0,0,-44],
     ![0,44,-44,-22,0,-44,0,22,-22,66,0],
     ![22,-44,0,0,-44,22,0,0,44,0,0],
     ![0,22,-66,-44,-22,-44,22,22,22,66,22],
     ![-22,22,0,66,44,22,22,-22,-44,-22,-66]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse48 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![52,0,29,31,56,64,37],
     ![22,40,10,53,9,36,31],
     ![31,8,14,53,28,42,25],
     ![50,10,43,15,50,32,1],
     ![20,61,37,8,8,34,33],
     ![29,1,19,44,41,64,3],
     ![65,14,49,64,9,63,4]]

/-- Joint address 48: signed shape 31, six-set 51. -/
theorem accept48 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 48) (B 48)).det = 0 ∧ 7 ≤ (bank ξ (A 48) (B 48)).rank := by
  have row : A 48 = ![0,1,2,6,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 48 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector48 inverse48
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector48 2) = 27 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
