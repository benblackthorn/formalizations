module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector37 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![44,0,0,0,0,-44,-44,-44,0,44,44],
     ![-44,-44,-44,44,44,44,44,0,0,0,-44],
     ![44,0,0,0,0,-44,0,-44,0,44,0],
     ![0,0,44,-44,0,0,0,44,0,-44,0],
     ![-44,0,0,0,0,44,44,44,0,-44,-44],
     ![0,0,-44,44,0,0,0,-44,0,44,0],
     ![-44,0,0,0,0,44,0,44,0,-44,0],
     ![44,44,44,-44,-44,-44,-44,0,0,0,44]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse37 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![54,11,60,52,24,3,64],
     ![43,11,60,52,62,59,35],
     ![20,59,66,17,60,51,37],
     ![22,19,22,5,13,41,39],
     ![18,53,52,44,23,62,61],
     ![62,30,36,46,21,15,46],
     ![14,5,32,55,51,22,1]]

/-- Joint address 37: signed shape 26, six-set 305. -/
theorem accept37 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 37) (B 37)).det = 0 ∧ 7 ≤ (bank ξ (A 37) (B 37)).rank := by
  have row : A 37 = ![1,2,4,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 37 = ![3,4,6,9,0,5,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector37 inverse37
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector37 2) = 47 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
