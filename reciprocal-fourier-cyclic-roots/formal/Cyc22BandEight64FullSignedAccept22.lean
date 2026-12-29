module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector22 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![44,-44,-44,-44,0,44,0,0,0,0,44],
     ![44,0,-88,0,44,0,0,0,0,-44,44],
     ![0,0,-44,0,0,0,0,0,44,-44,44],
     ![-44,0,0,-44,-44,44,44,-44,0,44,44],
     ![44,0,-88,0,44,0,0,0,0,-44,44],
     ![-44,0,44,0,-44,44,0,-44,44,-44,44],
     ![0,-44,44,-44,-44,88,0,-44,0,0,44],
     ![0,-44,88,0,-44,0,-44,44,44,0,-44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse22 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![66,58,5,6,29,17,13],
     ![20,58,5,6,60,38,44],
     ![6,47,26,58,23,46,47],
     ![9,61,18,26,46,3,22],
     ![23,19,33,5,43,63,60],
     ![38,55,20,33,40,25,27],
     ![9,41,34,66,47,33,30]]

/-- Joint address 22: signed shape 23, six-set 305. -/
theorem accept22 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 22) (B 22)).det = 0 ∧ 7 ≤ (bank ξ (A 22) (B 22)).rank := by
  have row : A 22 = ![1,2,4,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 22 = ![2,5,6,9,0,3,4,5] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector22 inverse22
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector22 2) = 21 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
