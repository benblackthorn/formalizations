module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel235 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-5,-10,-4,2,-3,3,-2,4,10,5],
     ![0,6,23,7,2,8,-8,-2,-7,-23,-6],
     ![0,-10,-9,-8,-7,5,-5,7,8,9,10],
     ![0,9,-4,5,3,-10,10,-3,-5,4,-9],
     ![0,-12,-2,-3,7,6,-6,-7,3,2,12],
     ![0,-16,12,-4,2,19,-19,-2,4,-12,16],
     ![0,16,-12,4,-2,-19,19,2,-4,12,-16],
     ![0,12,2,3,-7,-6,6,7,-3,-2,-12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 235: ordered column 49, short triple 0, long set 27. -/
theorem accept235 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 235) (B 235)).det = 0 := by
  have hr : A 235 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 235 = ![1,2,3,5,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel235 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel235 0) = 30 := by decide
    rw [hw]
    decide

private def kernel236 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,4,-5,-14,-1,1,14,5,-4,-2],
     ![0,2,-7,17,19,-1,1,-19,-17,7,-2],
     ![0,4,-3,-10,-6,-13,13,6,10,3,-4],
     ![0,-8,6,-2,1,15,-15,-1,2,-6,8],
     ![0,4,8,-10,-6,9,-9,6,10,-8,-4],
     ![0,16,-1,4,-2,-8,8,2,-4,1,-16],
     ![0,-16,1,-4,2,8,-8,-2,4,-1,16],
     ![0,-4,-8,10,6,-9,9,-6,-10,8,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 236: ordered column 50, short triple 0, long set 27. -/
theorem accept236 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 236) (B 236)).det = 0 := by
  have hr : A 236 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 236 = ![1,2,3,5,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel236 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel236 0) = 48 := by decide
    rw [hw]
    decide

private def kernel237 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,5,-1,-7,-2,3,-3,2,7,1,-5],
     ![0,5,-1,4,9,3,-3,-9,-4,1,-5],
     ![0,-1,-2,-3,-4,-5,5,4,3,2,1],
     ![0,-9,4,6,-3,-1,1,3,-6,-4,9],
     ![0,2,15,-5,-14,-1,1,14,5,-15,-2],
     ![0,12,-9,3,4,-6,6,-4,-3,9,-12],
     ![0,-4,-8,-1,6,2,-2,-6,1,8,4],
     ![0,-10,2,3,4,5,-5,-4,-3,-2,10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 237: ordered column 51, short triple 0, long set 27. -/
theorem accept237 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 237) (B 237)).det = 0 := by
  have hr : A 237 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 237 = ![1,2,3,5,2,5,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel237 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel237 0) = 41 := by decide
    rw [hw]
    decide

private def kernel238 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-12,-2,8,-4,-5,5,4,-8,2,12],
     ![0,-1,9,8,-4,-5,5,4,-8,-9,1],
     ![0,-2,-4,-6,3,1,-1,-3,6,4,2],
     ![0,15,-3,-10,5,9,-9,-5,10,3,-15],
     ![0,-12,-2,8,-4,-5,5,4,-8,2,12],
     ![0,17,12,-4,-9,-3,3,9,4,-12,-17],
     ![0,3,6,-2,-10,-7,7,10,2,-6,-3],
     ![0,-8,-16,-2,23,15,-15,-23,2,16,8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 238: ordered column 52, short triple 0, long set 27. -/
theorem accept238 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 238) (B 238)).det = 0 := by
  have hr : A 238 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 238 = ![1,2,3,5,3,4,5,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel238 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel238 0) = 17 := by decide
    rw [hw]
    decide

private def kernel239 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,5,-1,-7,-2,3,-3,2,7,1,-5],
     ![0,5,-1,4,9,3,-3,-9,-4,1,-5],
     ![0,-1,-2,-3,-4,-5,5,4,3,2,1],
     ![0,-9,4,6,-3,-1,1,3,-6,-4,9],
     ![0,10,-2,-3,-4,-5,5,4,3,2,-10],
     ![0,4,8,1,-6,-2,2,6,-1,-8,-4],
     ![0,-12,9,-3,-4,6,-6,4,3,-9,12],
     ![0,-2,-15,5,14,1,-1,-14,-5,15,2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 239: ordered column 53, short triple 0, long set 27. -/
theorem accept239 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 239) (B 239)).det = 0 := by
  have hr : A 239 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 239 = ![1,2,3,5,3,4,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel239 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel239 0) = 41 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
