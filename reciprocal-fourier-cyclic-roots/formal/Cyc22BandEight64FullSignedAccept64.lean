module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector64 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![44,0,0,0,-44,-44,44,-88,44,44,0],
     ![44,-44,44,-44,0,-44,44,-44,44,0,0],
     ![0,-44,44,0,44,44,44,-44,0,0,-88],
     ![44,44,-44,0,-44,-44,0,-44,44,44,0],
     ![44,0,44,44,-44,0,-44,-44,0,-44,44],
     ![0,-88,0,0,-44,44,44,44,0,44,-44],
     ![44,0,0,44,-44,44,-44,0,-44,44,-44],
     ![44,0,44,44,-88,44,-44,-44,0,0,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse64 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![13,6,17,58,41,52,28],
     ![34,4,56,61,27,60,63],
     ![2,62,64,41,30,3,52],
     ![1,13,20,49,10,23,13],
     ![33,0,40,65,56,32,30],
     ![22,3,29,49,37,47,38],
     ![15,38,16,33,46,48,66]]

/-- Joint address 64: signed shape 34, six-set 344. -/
theorem accept64 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 64) (B 64)).det = 0 ∧ 7 ≤ (bank ξ (A 64) (B 64)).rank := by
  have row : A 64 = ![1,3,5,6,7,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 64 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector64 inverse64
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector64 2) = 34 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
