module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

private def vector21 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-44,44,44,-44,-44,0,0,-44,0,88],
     ![0,0,0,-44,44,44,-44,0,44,0,-44],
     ![44,44,0,-44,44,0,-88,-44,44,44,-44],
     ![0,-44,44,0,0,0,-44,0,0,0,44],
     ![44,0,44,-44,0,0,-44,0,0,0,0],
     ![-44,0,-44,0,44,44,0,0,44,0,-44],
     ![44,0,44,0,-44,-44,0,0,-44,0,44],
     ![0,44,0,-44,0,44,-44,0,44,-44,0]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse21 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![0,33,9,34,38,29,18],
     ![21,33,9,34,2,50,49],
     ![38,51,20,16,43,28,6],
     ![34,14,7,66,57,63,47],
     ![28,5,18,23,29,63,40],
     ![16,54,17,49,28,5,25],
     ![47,2,12,47,56,5,25]]

/-- Joint address 21: signed shape 22, six-set 312. -/
theorem accept21 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 21) (B 21)).det = 0 ∧ 7 ≤ (bank ξ (A 21) (B 21)).rank := by
  have row : A 21 = ![1,2,5,6,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 21 = ![2,5,6,9,0,2,3,7] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector21 inverse21
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector21 2) = 36 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
