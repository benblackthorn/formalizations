module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel225 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,5,2,-1,-15,15,1,-2,-5,3],
     ![0,-14,5,2,-1,7,-7,1,-2,-5,14],
     ![0,5,-1,4,-13,14,-14,13,-4,1,-5],
     ![0,12,-9,-8,15,-6,6,-15,8,9,-12],
     ![0,-7,8,-10,5,9,-9,-5,10,-8,7],
     ![0,9,7,-17,3,12,-12,-3,17,-7,-9],
     ![0,-9,-7,17,-3,-12,12,3,-17,7,9],
     ![0,7,-8,10,-5,-9,9,5,-10,8,-7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 225: ordered column 39, short triple 0, long set 27. -/
theorem accept225 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 225) (B 225)).det = 0 := by
  have hr : A 225 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 225 = ![1,2,3,5,1,2,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel225 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel225 0) = 41 := by decide
    rw [hw]
    decide

private def kernel226 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-10,2,3,-7,-6,6,7,-3,-2,10],
     ![0,1,2,14,4,-6,6,-4,-14,-2,-1],
     ![0,2,-7,-5,-3,-1,1,3,5,7,-2],
     ![0,7,3,-12,6,13,-13,-6,12,-3,-7],
     ![0,-6,-1,4,-2,-8,8,2,-4,1,6],
     ![0,-9,4,6,-3,-1,1,3,-6,-4,9],
     ![0,9,-4,-6,3,1,-1,-3,6,4,-9],
     ![0,6,1,-4,2,8,-8,-2,4,-1,-6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 226: ordered column 40, short triple 0, long set 27. -/
theorem accept226 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 226) (B 226)).det = 0 := by
  have hr : A 226 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 226 = ![1,2,3,5,1,3,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel226 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel226 0) = 39 := by decide
    rw [hw]
    decide

private def kernel227 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,-14,-21,5,9,-9,-5,21,14,-4],
     ![0,26,19,12,16,9,-9,-16,-12,-19,-26],
     ![0,-14,-17,-9,-12,-4,4,12,9,17,14],
     ![0,-16,12,18,-9,-14,14,9,-18,-12,16],
     ![0,7,3,-12,-5,2,-2,5,12,-3,-7],
     ![0,1,2,14,-7,-17,17,7,-14,-2,-1],
     ![0,-1,-2,-14,7,17,-17,-7,14,2,1],
     ![0,-7,-3,12,5,-2,2,-5,-12,3,7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 227: ordered column 41, short triple 0, long set 27. -/
theorem accept227 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 227) (B 227)).det = 0 := by
  have hr : A 227 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 227 = ![1,2,3,5,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel227 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel227 0) = 5 := by decide
    rw [hw]
    decide

private def kernel228 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,3,-5,-2,-10,4,-4,10,2,5,-3],
     ![0,3,6,9,12,4,-4,-12,-9,-6,-3],
     ![0,-5,1,-15,2,-14,14,-2,15,-1,5],
     ![0,-1,-2,8,-4,6,-6,4,-8,2,1],
     ![0,3,-5,-2,1,4,-4,-1,2,5,-3],
     ![0,7,3,-1,-5,2,-2,5,1,-3,-7],
     ![0,-4,3,-1,-5,-9,9,5,1,-3,4],
     ![0,-6,-1,4,9,3,-3,-9,-4,1,6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 228: ordered column 42, short triple 0, long set 27. -/
theorem accept228 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 228) (B 228)).det = 0 := by
  have hr : A 228 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 228 = ![1,2,3,5,1,4,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel228 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel228 0) = 45 := by decide
    rw [hw]
    decide

private def kernel229 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,-14,-10,5,-2,2,-5,10,14,-4],
     ![0,4,30,1,5,20,-20,-5,-1,-30,-4],
     ![0,-14,-6,-9,-12,7,-7,12,9,6,14],
     ![0,6,-10,18,2,-25,25,-2,-18,10,-6],
     ![0,-19,6,-2,1,4,-4,-1,2,-6,19],
     ![0,-5,1,-4,13,19,-19,-13,4,-1,5],
     ![0,5,-1,4,-13,-19,19,13,-4,1,-5],
     ![0,19,-6,2,-1,-4,4,1,-2,6,-19]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 229: ordered column 43, short triple 0, long set 27. -/
theorem accept229 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 229) (B 229)).det = 0 := by
  have hr : A 229 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 229 = ![1,2,3,5,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel229 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel229 0) = 37 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
