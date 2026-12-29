module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector19 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,0,0,0,0,0,0,0,0,0,0],
     ![44,-44,-44,44,44,44,0,-88,-88,0,88],
     ![-44,44,44,44,-44,-44,0,44,0,-44,0],
     ![-44,44,44,44,-44,-44,0,44,0,-44,0],
     ![0,-44,-44,44,-44,0,44,0,0,0,44],
     ![0,-44,-44,44,-44,0,44,0,0,0,44],
     ![-44,88,44,44,-88,-44,0,44,88,-44,-88],
     ![-44,88,44,44,-88,-44,0,44,88,-44,-88]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse19 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![17,22,1,60,6,3,36],
     ![55,53,42,41,13,3,0],
     ![21,16,19,1,12,23,46],
     ![25,57,21,34,54,64,59],
     ![18,29,20,39,46,33,52],
     ![38,50,7,20,23,0,4],
     ![19,25,42,46,47,9,36]]

/-- Joint address 19: signed shape 20, six-set 339. -/
theorem accept19 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 19) (B 19)).det = 0 ∧ 7 ≤ (bank ξ (A 19) (B 19)).rank := by
  have row : A 19 = ![1,3,4,7,8,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 19 = ![2,3,8,9,0,6,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector19 inverse19
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector19 2) = 36 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
