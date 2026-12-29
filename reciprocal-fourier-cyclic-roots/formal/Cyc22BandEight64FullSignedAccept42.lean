module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector42 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-44,0,0,-44,0,0,0,0,44,44],
     ![0,-44,44,44,0,44,0,-44,-44,-44,44],
     ![0,-44,0,0,-44,44,-44,44,44,0,0],
     ![44,-44,0,0,-44,44,-44,0,0,0,44],
     ![44,0,44,0,0,0,-44,0,0,-44,0],
     ![44,-44,0,44,0,0,-44,0,-44,0,44],
     ![0,44,0,0,0,44,-44,-44,-44,44,0],
     ![44,0,44,44,-44,0,-44,0,-44,-44,44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse42 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![18,43,30,43,62,32,30],
     ![30,41,66,41,5,34,15],
     ![5,43,30,43,13,19,48],
     ![58,33,3,5,29,43,17],
     ![54,50,22,66,20,47,31],
     ![31,66,26,36,38,16,47],
     ![33,28,20,18,28,23,37]]

/-- Joint address 42: signed shape 29, six-set 290. -/
theorem accept42 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 42) (B 42)).det = 0 ∧ 7 ≤ (bank ξ (A 42) (B 42)).rank := by
  have row : A 42 = ![1,2,4,5,6,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 42 = ![6,8,9,10,0,1,4,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector42 inverse42
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector42 2) = 32 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
