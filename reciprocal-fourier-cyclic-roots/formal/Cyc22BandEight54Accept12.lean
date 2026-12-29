module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel060 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-24,-4,-6,14,12,-12,-14,6,4,24],
     ![0,12,24,3,4,-6,6,-4,-3,-24,-12],
     ![0,-12,-24,-3,-4,6,-6,4,3,24,12],
     ![0,24,4,6,-14,-12,12,14,-6,-4,-24],
     ![0,8,-6,13,10,-4,4,-10,-13,6,-8],
     ![0,10,20,8,-4,6,-6,4,-8,-20,-10],
     ![0,-10,-20,-8,4,-6,6,-4,8,20,10],
     ![0,-8,6,-13,-10,4,-4,10,13,-6,8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 60: ordered column 72, short triple 0, long set 156. -/
theorem accept060 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 60) (B 60)).det = 0 := by
  have hr : A 60 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 60 = ![1,2,9,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel060 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel060 0) = 52 := by decide
    rw [hw]
    decide

private def kernel061 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,16,32,26,42,-8,8,-42,-26,-32,-16],
     ![0,-8,17,-13,12,-7,7,-12,13,-17,8],
     ![0,8,-17,13,-12,7,-7,12,-13,17,-8],
     ![0,-16,-32,-26,-42,8,-8,42,26,32,16],
     ![0,24,-7,61,-36,65,-65,36,-61,7,-24],
     ![0,8,-6,24,-34,40,-40,34,-24,6,-8],
     ![0,-8,6,-24,34,-40,40,-34,24,-6,8],
     ![0,-24,7,-61,36,-65,65,-36,61,-7,24]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 61: ordered column 72, short triple 0, long set 175. -/
theorem accept061 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 61) (B 61)).det = 0 := by
  have hr : A 61 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 61 = ![1,2,9,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel061 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel061 0) = 53 := by decide
    rw [hw]
    decide

private def kernel062 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,13,4,6,-3,-1,1,3,-6,-4,-13],
     ![0,-1,-13,-3,7,6,-6,-7,3,13,1],
     ![0,1,13,3,-7,-6,6,7,-3,-13,-1],
     ![0,-13,-4,-6,3,1,-1,-3,6,4,13],
     ![0,-27,-21,7,24,8,-8,-24,-7,21,27],
     ![0,1,13,3,-7,-6,6,7,-3,-13,-1],
     ![0,-1,-13,-3,7,6,-6,-7,3,13,1],
     ![0,27,21,-7,-24,-8,8,24,7,-21,-27]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 62: ordered column 74, short triple 0, long set 27. -/
theorem accept062 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 62) (B 62)).det = 0 := by
  have hr : A 62 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 62 = ![1,2,9,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel062 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel062 0) = 62 := by decide
    rw [hw]
    decide

private def kernel063 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,3,-5,-2,-10,4,-4,10,2,5,-3],
     ![0,4,-3,1,5,9,-9,-5,-1,3,-4],
     ![0,-4,3,-1,-5,-9,9,5,1,-3,4],
     ![0,-3,5,2,10,-4,4,-10,-2,-5,3],
     ![0,-2,-4,-6,3,1,-1,-3,6,4,2],
     ![0,7,3,-1,6,2,-2,-6,1,-3,-7],
     ![0,-7,-3,1,-6,-2,2,6,-1,3,7],
     ![0,2,4,6,-3,-1,1,3,-6,-4,-2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 63: ordered column 74, short triple 0, long set 47. -/
theorem accept063 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 63) (B 63)).det = 0 := by
  have hr : A 63 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 63 = ![1,2,9,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel063 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel063 0) = 45 := by decide
    rw [hw]
    decide

private def kernel064 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-10,2,3,-7,16,-16,7,-3,-2,10],
     ![0,-6,10,4,-13,3,-3,13,-4,-10,6],
     ![0,6,-10,-4,13,-3,3,-13,4,10,-6],
     ![0,10,-2,-3,7,-16,16,-7,3,2,-10],
     ![0,3,-5,9,1,15,-15,-1,-9,5,-3],
     ![0,6,-10,-4,-9,8,-8,9,4,10,-6],
     ![0,-6,10,4,9,-8,8,-9,-4,-10,6],
     ![0,-3,5,-9,-1,-15,15,1,9,-5,3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 64: ordered column 74, short triple 0, long set 60. -/
theorem accept064 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 64) (B 64)).det = 0 := by
  have hr : A 64 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 64 = ![1,2,9,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel064 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel064 0) = 53 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
