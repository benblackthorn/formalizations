module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector20 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-44,44,-44,0,44,0,0,44,-44,44,-44],
     ![0,0,0,-44,44,0,44,-44,44,-44,0],
     ![0,0,0,-44,44,0,44,-44,44,-44,0],
     ![-44,44,-44,0,44,0,0,44,-44,44,-44],
     ![0,-44,44,0,0,0,0,-44,88,-44,0],
     ![0,0,0,0,0,0,0,0,0,0,0],
     ![-44,0,0,0,44,-44,44,0,0,0,0],
     ![-44,0,0,0,44,-44,44,0,0,0,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse20 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![46,9,23,34,42,24,63],
     ![0,24,39,46,16,53,5],
     ![36,50,31,40,57,18,62],
     ![40,25,5,53,11,34,32],
     ![44,1,33,11,21,48,62],
     ![37,59,1,63,46,24,48],
     ![44,47,7,65,63,52,40]]

/-- Joint address 20: signed shape 21, six-set 339. -/
theorem accept20 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 20) (B 20)).det = 0 ∧ 7 ≤ (bank ξ (A 20) (B 20)).rank := by
  have row : A 20 = ![1,3,4,7,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 20 = ![2,4,7,9,0,1,3,8] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector20 inverse20
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector20 2) = 26 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
