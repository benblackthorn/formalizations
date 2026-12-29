module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel200 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-5,12,-4,2,8,-8,-2,4,-12,5],
     ![0,2,-7,-5,-3,-1,1,3,5,7,-2],
     ![0,-3,5,2,-1,7,-7,1,-2,-5,3],
     ![0,6,-10,7,2,-14,14,-2,-7,10,-6],
     ![0,-2,7,-6,3,1,-1,-3,6,-7,2],
     ![0,-4,3,-1,-5,2,-2,5,1,-3,4],
     ![0,4,-3,1,5,-2,2,-5,-1,3,-4],
     ![0,2,-7,6,-3,-1,1,3,-6,7,-2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 200: ordered column 14, short triple 0, long set 27. -/
theorem accept200 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 200) (B 200)).det = 0 := by
  have hr : A 200 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 200 = ![0,1,2,8,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel200 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel200 0) = 18 := by decide
    rw [hw]
    decide

private def kernel201 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,1,7,13,-3,3,-13,-7,-1,-6],
     ![0,2,-7,-16,-14,-1,1,14,16,7,-2],
     ![0,-3,-6,13,10,7,-7,-10,-13,6,3],
     ![0,-5,12,-4,-9,-3,3,9,4,-12,5],
     ![0,5,-12,4,9,3,-3,-9,-4,12,-5],
     ![0,-8,6,-2,1,-18,18,-1,2,-6,8],
     ![0,7,3,10,-16,13,-13,16,-10,-3,-7],
     ![0,-4,3,-12,6,2,-2,-6,12,-3,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 201: ordered column 15, short triple 0, long set 27. -/
theorem accept201 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 201) (B 201)).det = 0 := by
  have hr : A 201 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 201 = ![0,1,2,8,1,5,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel201 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel201 0) = 1 := by decide
    rw [hw]
    decide

private def kernel202 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,-3,1,5,-2,2,-5,-1,3,-4],
     ![0,5,-1,-7,-2,3,-3,2,7,1,-5],
     ![0,-2,-4,5,3,1,-1,-3,-5,4,2],
     ![0,-7,8,1,-6,-2,2,6,-1,-8,7],
     ![0,-9,-7,6,8,-1,1,-8,-6,7,9],
     ![0,2,4,-5,-3,-1,1,3,5,-4,-2],
     ![0,4,8,1,-6,-2,2,6,-1,-8,-4],
     ![0,3,-5,-2,1,4,-4,-1,2,5,-3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 202: ordered column 16, short triple 0, long set 27. -/
theorem accept202 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 202) (B 202)).det = 0 := by
  have hr : A 202 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 202 = ![0,1,2,8,1,6,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel202 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel202 0) = 33 := by decide
    rw [hw]
    decide

private def kernel203 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,10,-2,19,-4,17,-17,4,-19,2,-10],
     ![0,-4,-8,-23,-5,-9,9,5,23,8,4],
     ![0,-5,12,-4,24,-14,14,-24,4,-12,5],
     ![0,-1,-2,8,-15,6,-6,15,-8,2,1],
     ![0,7,3,10,-5,2,-2,5,-10,-3,-7],
     ![0,-10,-9,14,-18,5,-5,18,-14,9,10],
     ![0,1,2,-8,15,-6,6,-15,8,-2,-1],
     ![0,2,4,-16,8,-1,1,-8,16,-4,-2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 203: ordered column 17, short triple 0, long set 27. -/
theorem accept203 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 203) (B 203)).det = 0 := by
  have hr : A 203 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 203 = ![0,1,2,8,2,3,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel203 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel203 0) = 5 := by decide
    rw [hw]
    decide

private def kernel204 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-10,24,-8,15,-6,6,-15,8,-24,10],
     ![0,-7,-14,1,-17,-2,2,17,-1,14,7],
     ![0,5,-1,15,-13,25,-25,13,-15,1,-5],
     ![0,12,-9,-8,15,-17,17,-15,8,9,-12],
     ![0,-3,5,2,10,-15,15,-10,-2,-5,3],
     ![0,2,-7,-5,8,-12,12,-8,5,7,-2],
     ![0,-2,7,5,-8,12,-12,8,-5,-7,2],
     ![0,3,-5,-2,-10,15,-15,10,2,5,-3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 204: ordered column 18, short triple 0, long set 27. -/
theorem accept204 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 204) (B 204)).det = 0 := by
  have hr : A 204 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 204 = ![0,1,2,8,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel204 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel204 0) = 63 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
