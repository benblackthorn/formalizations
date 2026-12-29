module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel205 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,1,7,13,-3,3,-13,-7,-1,-6],
     ![0,2,-7,-16,-14,-1,1,14,16,7,-2],
     ![0,-3,-6,13,10,7,-7,-10,-13,6,3],
     ![0,-5,12,-4,-9,-3,3,9,4,-12,5],
     ![0,4,-3,12,-6,-2,2,6,-12,3,-4],
     ![0,-7,-3,-10,16,-13,13,-16,10,3,7],
     ![0,8,-6,2,-1,18,-18,1,-2,6,-8],
     ![0,-5,12,-4,-9,-3,3,9,4,-12,5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 205: ordered column 19, short triple 0, long set 27. -/
theorem accept205 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 205) (B 205)).det = 0 := by
  have hr : A 205 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 205 = ![0,1,2,8,2,4,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel205 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel205 0) = 1 := by decide
    rw [hw]
    decide

private def kernel206 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,9,18,5,14,12,-12,-14,-5,-18,-9],
     ![0,3,-27,-35,-10,4,-4,10,35,27,-3],
     ![0,1,13,14,4,5,-5,-4,-14,-13,-1],
     ![0,-13,-4,16,-8,-21,21,8,-16,4,13],
     ![0,8,5,-9,10,7,-7,-10,9,-5,-8],
     ![0,-4,3,-12,-5,13,-13,5,12,-3,4],
     ![0,4,-3,12,5,-13,13,-5,-12,3,-4],
     ![0,-8,-5,9,-10,-7,7,10,-9,5,8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 206: ordered column 20, short triple 0, long set 27. -/
theorem accept206 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 206) (B 206)).det = 0 := by
  have hr : A 206 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 206 = ![0,1,2,8,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel206 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel206 0) = 8 := by decide
    rw [hw]
    decide

private def kernel207 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,14,6,9,1,-7,7,-1,-9,-6,-14],
     ![0,-21,-20,-8,4,5,-5,-4,8,20,21],
     ![0,26,19,1,-17,-13,13,17,-1,-19,-26],
     ![0,-19,-5,-2,12,15,-15,-12,2,5,19],
     ![0,-10,2,3,4,5,-5,-4,-3,-2,10],
     ![0,-7,-14,1,5,-2,2,-5,-1,14,7],
     ![0,7,14,-1,-5,2,-2,5,1,-14,-7],
     ![0,10,-2,-3,-4,-5,5,4,3,2,-10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 207: ordered column 21, short triple 0, long set 27. -/
theorem accept207 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 207) (B 207)).det = 0 := by
  have hr : A 207 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 207 = ![0,1,2,8,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel207 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel207 0) = 9 := by decide
    rw [hw]
    decide

private def kernel208 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,4,17,-3,-1,1,3,-17,-4,-2],
     ![0,-25,-6,2,-12,-15,15,12,-2,6,25],
     ![0,10,9,-3,7,-5,5,-7,3,-9,-10],
     ![0,13,-7,-16,8,21,-21,-8,16,7,-13],
     ![0,-16,1,7,2,8,-8,-2,-7,-1,16],
     ![0,14,-16,-2,1,4,-4,-1,2,16,-14],
     ![0,10,9,-3,7,-5,5,-7,3,-9,-10],
     ![0,-8,6,-2,-10,-7,7,10,2,-6,8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 208: ordered column 22, short triple 0, long set 27. -/
theorem accept208 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 208) (B 208)).det = 0 := by
  have hr : A 208 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 208 = ![0,1,2,8,2,5,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel208 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel208 0) = 33 := by decide
    rw [hw]
    decide

private def kernel209 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,-3,1,5,-2,2,-5,-1,3,-4],
     ![0,5,-1,-7,-2,3,-3,2,7,1,-5],
     ![0,-2,-4,5,3,1,-1,-3,-5,4,2],
     ![0,-7,8,1,-6,-2,2,6,-1,-8,7],
     ![0,-3,5,2,-1,-4,4,1,-2,-5,3],
     ![0,-4,-8,-1,6,2,-2,-6,1,8,4],
     ![0,-2,-4,5,3,1,-1,-3,-5,4,2],
     ![0,9,7,-6,-8,1,-1,8,6,-7,-9]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 209: ordered column 23, short triple 0, long set 27. -/
theorem accept209 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 209) (B 209)).det = 0 := by
  have hr : A 209 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 209 = ![0,1,2,8,3,4,5,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel209 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel209 0) = 33 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
