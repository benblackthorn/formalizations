module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel030 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-26,-41,-12,17,24,-24,-17,12,41,26],
     ![0,24,26,28,-14,10,-10,14,-28,-26,-24],
     ![0,-24,-26,-28,14,-10,10,-14,28,26,24],
     ![0,26,41,12,-17,-24,24,17,-12,-41,-26],
     ![0,6,1,18,13,8,-8,-13,-18,-1,-6],
     ![0,34,24,-8,4,-6,6,-4,8,-24,-34],
     ![0,-34,-24,8,-4,6,-6,4,-8,24,34],
     ![0,-6,-1,-18,-13,-8,8,13,18,1,6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 30: ordered column 67, short triple 0, long set 156. -/
theorem accept030 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 30) (B 30)).det = 0 := by
  have hr : A 30 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 30 = ![1,2,9,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel030 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel030 0) = 60 := by decide
    rw [hw]
    decide

private def kernel031 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,-13,8,-4,17,-17,4,-8,13,1],
     ![0,6,12,18,2,8,-8,-2,-18,-12,-6],
     ![0,-6,-12,-18,-2,-8,8,2,18,12,6],
     ![0,1,13,-8,4,-17,17,-4,8,-13,-1],
     ![0,7,25,10,28,-9,9,-28,-10,-25,-7],
     ![0,14,6,-2,-10,4,-4,10,2,-6,-14],
     ![0,-14,-6,2,10,-4,4,-10,-2,6,14],
     ![0,-7,-25,-10,-28,9,-9,28,10,25,7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 31: ordered column 67, short triple 0, long set 175. -/
theorem accept031 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 31) (B 31)).det = 0 := by
  have hr : A 31 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 31 = ![1,2,9,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel031 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel031 0) = 8 := by decide
    rw [hw]
    decide

private def kernel032 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-6,10,15,-13,25,-25,13,-15,-10,6],
     ![0,-19,6,9,-21,4,-4,21,-9,-6,19],
     ![0,19,-6,-9,21,-4,4,-21,9,6,-19],
     ![0,6,-10,-15,13,-25,25,-13,15,10,-6],
     ![0,4,8,-21,5,-2,2,-5,21,-8,-4],
     ![0,1,24,-8,-7,-6,6,7,8,-24,-1],
     ![0,-1,-24,8,7,6,-6,-7,-8,24,1],
     ![0,-4,-8,21,-5,2,-2,5,-21,8,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 32: ordered column 70, short triple 0, long set 27. -/
theorem accept032 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 32) (B 32)).det = 0 := by
  have hr : A 32 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 32 = ![1,2,9,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel032 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel032 0) = 48 := by decide
    rw [hw]
    decide

private def kernel033 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,-7,6,8,-1,1,-8,-6,7,-2],
     ![0,10,-2,-3,-4,-5,5,4,3,2,-10],
     ![0,-10,2,3,4,5,-5,-4,-3,-2,10],
     ![0,-2,7,-6,-8,1,-1,8,6,-7,2],
     ![0,-5,1,-4,-9,-3,3,9,4,-1,5],
     ![0,7,14,-1,-5,2,-2,5,1,-14,-7],
     ![0,-7,-14,1,5,-2,2,-5,-1,14,7],
     ![0,5,-1,4,9,3,-3,-9,-4,1,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 33: ordered column 70, short triple 0, long set 47. -/
theorem accept033 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 33) (B 33)).det = 0 := by
  have hr : A 33 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 33 = ![1,2,9,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel033 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel033 0) = 11 := by decide
    rw [hw]
    decide

private def kernel034 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,-6,2,21,-4,4,-21,-2,6,3],
     ![0,18,3,-12,-5,-9,9,5,12,-3,-18],
     ![0,-18,-3,12,5,9,-9,-5,-12,3,18],
     ![0,3,6,-2,-21,4,-4,21,2,-6,-3],
     ![0,-9,-7,28,-14,10,-10,14,-28,7,9],
     ![0,-5,-21,7,2,19,-19,-2,-7,21,5],
     ![0,5,21,-7,-2,-19,19,2,7,-21,-5],
     ![0,9,7,-28,14,-10,10,-14,28,-7,-9]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 34: ordered column 70, short triple 0, long set 60. -/
theorem accept034 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 34) (B 34)).det = 0 := by
  have hr : A 34 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 34 = ![1,2,9,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel034 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel034 0) = 39 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
