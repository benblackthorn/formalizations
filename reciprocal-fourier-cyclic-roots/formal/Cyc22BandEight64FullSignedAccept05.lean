module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector05 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-44,0,0,0,0,88,0,0,0,-44],
     ![0,-44,0,0,0,-44,44,-44,44,44,0],
     ![44,44,0,44,0,-44,0,-44,0,-44,0],
     ![0,-44,-44,0,44,0,0,44,44,0,-44],
     ![44,-44,0,0,44,0,0,-44,0,44,-44],
     ![0,0,-44,44,44,44,0,0,0,-44,-44],
     ![0,0,-44,44,44,44,-44,0,0,0,-44],
     ![44,0,0,0,0,0,0,44,0,0,-88]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse05 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![36,41,39,14,31,55,39],
     ![27,5,26,54,65,62,48],
     ![61,44,1,33,16,34,54],
     ![18,40,26,7,45,33,35],
     ![1,19,21,21,26,58,30],
     ![9,39,39,20,8,53,62],
     ![54,44,59,46,42,6,38]]

/-- Joint address 5: signed shape 10, six-set 290. -/
theorem accept05 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 5) (B 5)).det = 0 ∧ 7 ≤ (bank ξ (A 5) (B 5)).rank := by
  have row : A 5 = ![1,2,4,5,6,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 5 = ![1,2,3,5,0,4,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector05 inverse05
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector05 2) = 56 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
