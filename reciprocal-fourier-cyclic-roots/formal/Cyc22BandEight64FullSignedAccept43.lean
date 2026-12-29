module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector43 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,0,0,44,44,-44,-44,44,44,-44,-44],
     ![-44,0,44,0,0,-44,-44,44,44,0,0],
     ![-44,0,44,-44,0,0,0,0,0,0,44],
     ![-88,0,88,0,0,0,0,0,0,0,0],
     ![44,0,-44,-44,0,-44,-44,44,44,0,44],
     ![0,0,0,0,44,-44,0,0,44,-44,0],
     ![-44,0,44,-44,-44,-44,44,-44,44,44,44],
     ![0,0,0,-44,0,-44,0,0,44,0,44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse43 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![8,38,37,45,39,47,53],
     ![8,30,1,32,8,0,12],
     ![62,38,37,45,57,34,4],
     ![29,36,30,14,55,34,62],
     ![8,40,14,19,47,10,51],
     ![6,33,10,25,53,48,12],
     ![51,16,61,32,60,59,27]]

/-- Joint address 43: signed shape 29, six-set 305. -/
theorem accept43 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 43) (B 43)).det = 0 ∧ 7 ≤ (bank ξ (A 43) (B 43)).rank := by
  have row : A 43 = ![1,2,4,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 43 = ![6,8,9,10,0,1,4,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector43 inverse43
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector43 2) = 43 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
