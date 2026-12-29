module

public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedCyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

/- Two addresses share the same literal witness, not the same
row set. Keep one copy of the data and check each bank separately. -/
private def vector33 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![66,0,-66,-22,44,22,0,0,-22,-44,22],
     ![44,0,-44,-22,22,22,0,0,-22,-22,22],
     ![0,0,0,-22,0,22,22,-22,-22,0,22],
     ![0,0,0,44,22,-66,-44,44,66,-22,-44],
     ![-66,0,66,22,-44,-22,0,0,22,44,-22],
     ![0,0,0,-44,-22,66,44,-44,-66,22,44],
     ![0,0,0,22,0,-22,-22,22,22,0,-22],
     ![-44,0,44,22,-22,-22,0,0,22,22,-22]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

private def inverse33 : Matrix (Fin 7) (Fin 7) (ZMod 67) :=
  Matrix.of
   ![![31,12,9,26,56,66,1],
     ![16,18,38,4,18,31,63],
     ![9,42,62,57,52,52,36],
     ![30,7,31,49,31,22,58],
     ![55,31,35,13,56,16,40],
     ![48,51,37,36,23,65,63],
     ![13,40,56,16,32,16,7]]

/-- Joint address 33: signed shape 26, six-set 109. -/
theorem accept33 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 33) (B 33)).det = 0 ∧ 7 ≤ (bank ξ (A 33) (B 33)).rank := by
  have row : A 33 = ![0,1,4,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 33 = ![3,4,6,9,0,5,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector33 inverse33
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector33 2) = 30 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

/-- Joint address 35: signed shape 26, six-set 179. -/
theorem accept35 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 35) (B 35)).det = 0 ∧ 7 ≤ (bank ξ (A 35) (B 35)).rank := by
  have row : A 35 = ![0,2,4,7,9,10,1,10] := by
    funext i
    fin_cases i <;> rfl
  have col : B 35 = ![3,4,6,9,0,5,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [row,col]
  apply signed_certificate hξ _ _ vector33 inverse33
  · intro i
    fin_cases i <;> decide +kernel
  · have h : packetRead (9 : ZMod 67) (vector33 2) = 30 := by decide
    rw [h]
    decide
  · intro i
    fin_cases i <;> decide +kernel

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
