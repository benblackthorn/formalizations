module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel195 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,-6,2,10,-4,4,-10,-2,6,3],
     ![0,10,9,-3,-15,-5,5,15,3,-9,-10],
     ![0,-15,-19,10,17,13,-13,-17,-10,19,15],
     ![0,8,16,-9,-12,-4,4,12,9,-16,-8],
     ![0,-5,-10,7,2,8,-8,-2,-7,10,5],
     ![0,6,12,-4,-9,-3,3,9,4,-12,-6],
     ![0,-10,2,-8,15,-6,6,-15,8,-2,10],
     ![0,9,-4,5,-8,1,-1,8,-5,4,-9]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 195: ordered column 9, short triple 0, long set 27. -/
theorem accept195 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 195) (B 195)).det = 0 := by
  have hr : A 195 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 195 = ![0,1,2,8,1,2,3,5] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel195 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel195 0) = 65 := by decide
    rw [hw]
    decide

private def kernel196 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-10,13,-8,15,-6,6,-15,8,-13,10],
     ![0,4,-3,1,-17,-2,2,17,-1,3,-4],
     ![0,-6,-12,15,-2,25,-25,2,-15,12,6],
     ![0,12,2,-8,4,-17,17,-4,8,-2,-12],
     ![0,-10,13,-8,15,-6,6,-15,8,-13,10],
     ![0,-6,10,-7,-2,-8,8,2,7,-10,6],
     ![0,6,-10,7,2,8,-8,-2,-7,10,-6],
     ![0,10,-13,8,-15,6,-6,15,-8,13,-10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 196: ordered column 10, short triple 0, long set 27. -/
theorem accept196 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 196) (B 196)).det = 0 := by
  have hr : A 196 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 196 = ![0,1,2,8,1,2,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel196 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel196 0) = 39 := by decide
    rw [hw]
    decide

private def kernel197 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,7,14,10,6,2,-2,-6,-10,-14,-7],
     ![0,-16,-21,-15,-9,-3,3,9,15,21,16],
     ![0,13,15,6,-3,-1,1,3,-6,-15,-13],
     ![0,-4,-8,-1,6,2,-2,-6,1,8,4],
     ![0,4,8,1,5,-2,2,-5,-1,-8,-4],
     ![0,6,1,-4,-9,-3,3,9,4,-1,-6],
     ![0,-6,-1,4,9,3,-3,-9,-4,1,6],
     ![0,-4,-8,-1,-5,2,-2,5,1,8,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 197: ordered column 11, short triple 0, long set 27. -/
theorem accept197 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 197) (B 197)).det = 0 := by
  have hr : A 197 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 197 = ![0,1,2,8,1,3,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel197 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel197 0) = 5 := by decide
    rw [hw]
    decide

private def kernel198 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,12,7,13,-3,3,-13,-7,-12,-6],
     ![0,-9,-18,-16,-14,-1,1,14,16,18,9],
     ![0,8,5,13,-1,7,-7,1,-13,-5,-8],
     ![0,-5,1,-4,2,-3,3,-2,4,-1,5],
     ![0,-1,9,-3,7,-5,5,-7,3,-9,1],
     ![0,3,-5,-2,1,-7,7,-1,2,5,-3],
     ![0,-3,5,2,-1,7,-7,1,-2,-5,3],
     ![0,1,-9,3,-7,5,-5,7,-3,9,-1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 198: ordered column 12, short triple 0, long set 27. -/
theorem accept198 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 198) (B 198)).det = 0 := by
  have hr : A 198 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 198 = ![0,1,2,8,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel198 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel198 0) = 25 := by decide
    rw [hw]
    decide

private def kernel199 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,10,-2,19,-4,17,-17,4,-19,2,-10],
     ![0,-4,-8,-23,-5,-9,9,5,23,8,4],
     ![0,-5,12,-4,24,-14,14,-24,4,-12,5],
     ![0,-1,-2,8,-15,6,-6,15,-8,2,1],
     ![0,-2,-4,16,-8,1,-1,8,-16,4,2],
     ![0,-1,-2,8,-15,6,-6,15,-8,2,1],
     ![0,10,9,-14,18,-5,5,-18,14,-9,-10],
     ![0,-7,-3,-10,5,-2,2,-5,10,3,7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 199: ordered column 13, short triple 0, long set 27. -/
theorem accept199 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 199) (B 199)).det = 0 := by
  have hr : A 199 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 199 = ![0,1,2,8,1,4,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel199 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel199 0) = 5 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
