module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel090 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,23,68,25,70,-6,6,-70,-25,-68,-23],
     ![0,-50,-56,-106,-24,-63,63,24,106,56,50],
     ![0,50,56,106,24,63,-63,-24,-106,-56,-50],
     ![0,-23,-68,-25,-70,6,-6,70,25,68,23],
     ![0,-12,-24,-25,-26,6,-6,26,25,24,12],
     ![0,-30,-93,-68,-76,-7,7,76,68,93,30],
     ![0,30,93,68,76,7,-7,-76,-68,-93,-30],
     ![0,12,24,25,26,-6,6,-26,-25,-24,-12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 90: ordered column 76, short triple 0, long set 156. -/
theorem accept090 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 90) (B 90)).det = 0 := by
  have hr : A 90 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 90 = ![1,2,9,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel090 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel090 0) = 15 := by decide
    rw [hw]
    decide

private def kernel091 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,58,83,86,78,26,-26,-78,-86,-83,-58],
     ![0,26,8,67,-6,31,-31,6,-67,-8,-26],
     ![0,-26,-8,-67,6,-31,31,-6,67,8,26],
     ![0,-58,-83,-86,-78,-26,26,78,86,83,58],
     ![0,52,60,101,43,40,-40,-43,-101,-60,-52],
     ![0,53,51,60,58,23,-23,-58,-60,-51,-53],
     ![0,-53,-51,-60,-58,-23,23,58,60,51,53],
     ![0,-52,-60,-101,-43,-40,40,43,101,60,52]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 91: ordered column 76, short triple 0, long set 175. -/
theorem accept091 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 91) (B 91)).det = 0 := by
  have hr : A 91 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 91 = ![1,2,9,10,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel091 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel091 0) = 25 := by decide
    rw [hw]
    decide

private def kernel092 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-2,-4,16,3,1,-1,-3,-16,4,2],
     ![0,-25,-6,2,10,7,-7,-10,-2,6,25],
     ![0,25,6,-2,-10,-7,7,10,2,-6,-25],
     ![0,2,4,-16,-3,-1,1,3,16,-4,-2],
     ![0,-13,7,-17,-19,1,-1,19,17,-7,13],
     ![0,-21,13,14,4,5,-5,-4,-14,-13,21],
     ![0,21,-13,-14,-4,-5,5,4,14,13,-21],
     ![0,13,-7,17,19,-1,1,-19,-17,7,-13]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 92: ordered column 83, short triple 0, long set 27. -/
theorem accept092 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 92) (B 92)).det = 0 := by
  have hr : A 92 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 92 = ![1,3,8,10,1,2,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel092 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel092 0) = 17 := by decide
    rw [hw]
    decide

private def kernel093 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,8,5,13,-1,-4,4,1,-13,-5,-8],
     ![0,1,13,-8,-18,-6,6,18,8,-13,-1],
     ![0,-1,-13,8,18,6,-6,-18,-8,13,1],
     ![0,-8,-5,-13,1,4,-4,-1,13,5,8],
     ![0,-14,-17,-9,10,-4,4,-10,9,17,14],
     ![0,18,14,-1,-5,-9,9,5,1,-14,-18],
     ![0,-18,-14,1,5,9,-9,-5,-1,14,18],
     ![0,14,17,9,-10,4,-4,10,-9,-17,-14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 93: ordered column 83, short triple 0, long set 47. -/
theorem accept093 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 93) (B 93)).det = 0 := by
  have hr : A 93 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 93 = ![1,3,8,10,1,2,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel093 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel093 0) = 21 := by decide
    rw [hw]
    decide

private def kernel094 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,10,-13,-3,-15,17,-17,15,3,13,-10],
     ![0,15,8,-10,5,-2,2,-5,10,-8,-15],
     ![0,-15,-8,10,-5,2,-2,5,-10,8,15],
     ![0,-10,13,3,15,-17,17,-15,-3,-13,10],
     ![0,-1,9,-3,7,-16,16,-7,3,-9,1],
     ![0,-16,1,7,2,-14,14,-2,-7,-1,16],
     ![0,16,-1,-7,-2,14,-14,2,7,1,-16],
     ![0,1,-9,3,-7,16,-16,7,-3,9,-1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 94: ordered column 83, short triple 0, long set 60. -/
theorem accept094 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 94) (B 94)).det = 0 := by
  have hr : A 94 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 94 = ![1,3,8,10,1,2,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel094 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel094 0) = 63 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
