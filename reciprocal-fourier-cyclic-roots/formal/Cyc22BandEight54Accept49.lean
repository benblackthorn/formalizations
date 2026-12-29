module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel245 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![22,-6,-1,4,-24,25,-36,24,-15,23,-16],
     ![0,-17,21,-18,9,-8,8,2,-4,1,6],
     ![-11,-1,-2,-3,18,-5,27,-18,14,-9,-10],
     ![-11,24,-18,17,-3,-12,1,-8,5,-15,20],
     ![11,-20,15,-5,8,-1,12,3,-17,18,-24],
     ![11,10,9,-14,18,-27,5,-18,3,2,1],
     ![0,-6,-1,4,-2,-8,8,-9,18,-21,17],
     ![-22,16,-23,15,-24,36,-25,24,-4,1,6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 245: ordered column 57, short triple 0, long set 178. -/
theorem accept245 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 245) (B 245)).det = 0 := by
  have hr : A 245 = ![0,4,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 245 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel245 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel245 0) = 56 := by decide
    rw [hw]
    decide

private def kernel246 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,10,-13,8,-15,6,-6,15,-8,13,-10],
     ![0,6,-10,7,2,8,-8,-2,-7,10,-6],
     ![0,-6,10,-7,-2,-8,8,2,7,-10,6],
     ![0,-10,13,-8,15,-6,6,-15,8,-13,10],
     ![0,10,-13,8,-15,6,-6,15,-8,13,-10],
     ![0,-4,3,-1,17,2,-2,-17,1,-3,4],
     ![0,6,12,-15,2,-25,25,-2,15,-12,-6],
     ![0,-12,-2,8,-4,17,-17,4,-8,2,12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 246: ordered column 58, short triple 0, long set 27. -/
theorem accept246 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 246) (B 246)).det = 0 := by
  have hr : A 246 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 246 = ![1,2,9,10,0,1,2,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel246 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel246 0) = 28 := by decide
    rw [hw]
    decide

private def kernel247 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-7,-3,-10,5,-13,13,-5,10,3,7],
     ![0,-2,7,5,3,-10,10,-3,-5,-7,2],
     ![0,2,-7,-5,-3,10,-10,3,5,7,-2],
     ![0,7,3,10,-5,13,-13,5,-10,-3,-7],
     ![0,2,-7,-5,-3,10,-10,3,5,7,-2],
     ![0,2,15,-5,8,-12,12,-8,5,-15,-2],
     ![0,10,-13,8,-15,17,-17,15,-8,13,-10],
     ![0,-14,5,2,10,-15,15,-10,-2,-5,14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 247: ordered column 59, short triple 0, long set 27. -/
theorem accept247 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 247) (B 247)).det = 0 := by
  have hr : A 247 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 247 = ![1,2,9,10,0,1,3,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel247 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel247 0) = 53 := by decide
    rw [hw]
    decide

private def kernel248 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-5,-10,7,-9,8,-8,9,-7,10,5],
     ![0,-3,5,13,-12,-4,4,12,-13,-5,3],
     ![0,3,-5,-13,12,4,-4,-12,13,5,-3],
     ![0,5,10,-7,9,-8,8,-9,7,-10,-5],
     ![0,-18,-14,12,5,9,-9,-5,-12,14,18],
     ![0,-13,-4,5,14,1,-1,-14,-5,4,13],
     ![0,4,8,-21,16,-13,13,-16,21,-8,-4],
     ![0,27,10,4,-35,3,-3,35,-4,-10,-27]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 248: ordered column 60, short triple 0, long set 27. -/
theorem accept248 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 248) (B 248)).det = 0 := by
  have hr : A 248 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 248 = ![1,2,9,10,0,1,4,6] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel248 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel248 0) = 35 := by decide
    rw [hw]
    decide

private def kernel249 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,5,-9,-1,-4,4,1,9,-5,3],
     ![0,-4,3,-1,6,2,-2,-6,1,-3,4],
     ![0,4,-3,1,-6,-2,2,6,-1,3,-4],
     ![0,3,-5,9,1,4,-4,-1,-9,5,-3],
     ![0,6,1,-4,2,-14,14,-2,4,-1,-6],
     ![0,6,1,7,-9,8,-8,9,-7,-1,-6],
     ![0,-9,4,-5,-3,10,-10,3,5,-4,9],
     ![0,-3,-6,2,10,-4,4,-10,-2,6,3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 249: ordered column 61, short triple 0, long set 27. -/
theorem accept249 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 249) (B 249)).det = 0 := by
  have hr : A 249 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 249 = ![1,2,9,10,0,2,3,6] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel249 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel249 0) = 9 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
