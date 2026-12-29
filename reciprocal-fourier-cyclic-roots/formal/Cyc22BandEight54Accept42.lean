module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel210 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,4,17,-3,-1,1,3,-17,-4,-2],
     ![0,-25,-6,2,-12,-15,15,12,-2,6,25],
     ![0,10,9,-3,7,-5,5,-7,3,-9,-10],
     ![0,13,-7,-16,8,21,-21,-8,16,7,-13],
     ![0,8,-6,2,10,7,-7,-10,-2,6,-8],
     ![0,-10,-9,3,-7,5,-5,7,-3,9,10],
     ![0,-14,16,2,-1,-4,4,1,-2,-16,14],
     ![0,16,-1,-7,-2,-8,8,2,7,1,-16]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 210: ordered column 24, short triple 0, long set 27. -/
theorem accept210 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 210) (B 210)).det = 0 := by
  have hr : A 210 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 210 = ![0,1,2,8,3,4,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel210 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel210 0) = 33 := by decide
    rw [hw]
    decide

private def kernel211 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-4,14,-1,6,2,-2,-6,1,-14,4],
     ![0,-5,-10,-4,-9,-3,3,9,4,10,5],
     ![0,2,4,6,-3,10,-10,3,-6,-4,-2],
     ![0,7,-8,-1,6,-9,9,-6,1,8,-7],
     ![0,1,2,3,4,-6,6,-4,-3,-2,-1],
     ![0,-9,4,-5,-3,-1,1,3,5,-4,9],
     ![0,9,-4,5,3,1,-1,-3,-5,4,-9],
     ![0,-1,-2,-3,-4,6,-6,4,3,2,1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 211: ordered column 25, short triple 0, long set 27. -/
theorem accept211 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 211) (B 211)).det = 0 := by
  have hr : A 211 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 211 = ![0,1,2,8,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel211 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel211 0) = 32 := by decide
    rw [hw]
    decide

private def kernel212 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,5,2,10,7,-7,-10,-2,-5,3],
     ![0,10,-2,-14,-15,-5,5,15,14,2,-10],
     ![0,-15,-8,10,17,13,-13,-17,-10,8,15],
     ![0,8,5,2,-12,-15,15,12,-2,-5,-8],
     ![0,-5,-10,7,13,-3,3,-13,-7,10,5],
     ![0,3,-5,-2,-10,-7,7,10,2,5,-3],
     ![0,-3,5,2,10,7,-7,-10,-2,-5,3],
     ![0,5,10,-7,-13,3,-3,13,7,-10,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 212: ordered column 26, short triple 0, long set 27. -/
theorem accept212 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 212) (B 212)).det = 0 := by
  have hr : A 212 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 212 = ![0,1,2,8,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel212 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel212 0) = 29 := by decide
    rw [hw]
    decide

private def kernel213 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-9,4,6,-3,-1,1,3,-6,-4,9],
     ![0,-14,5,13,-12,-15,15,12,-13,-5,14],
     ![0,-1,-2,-3,7,6,-6,-7,3,2,1],
     ![0,24,-7,-16,8,10,-10,-8,16,7,-24],
     ![0,-9,4,6,-3,-1,1,3,-6,-4,9],
     ![0,5,-1,-7,-2,3,-3,2,7,1,-5],
     ![0,-5,1,7,2,-3,3,-2,-7,-1,5],
     ![0,9,-4,-6,3,1,-1,-3,6,4,-9]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 213: ordered column 27, short triple 0, long set 27. -/
theorem accept213 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 213) (B 213)).det = 0 := by
  have hr : A 213 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 213 = ![0,1,2,8,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel213 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel213 0) = 60 := by decide
    rw [hw]
    decide

private def kernel214 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,-6,2,10,-4,4,-10,-2,6,3],
     ![0,10,9,-3,-15,-5,5,15,3,-9,-10],
     ![0,-15,-19,10,17,13,-13,-17,-10,19,15],
     ![0,8,16,-9,-12,-4,4,12,9,-16,-8],
     ![0,-9,4,-5,8,-1,1,-8,5,-4,9],
     ![0,10,-2,8,-15,6,-6,15,-8,2,-10],
     ![0,-6,-12,4,9,3,-3,-9,-4,12,6],
     ![0,5,10,-7,-2,-8,8,2,7,-10,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 214: ordered column 28, short triple 0, long set 27. -/
theorem accept214 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 214) (B 214)).det = 0 := by
  have hr : A 214 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 214 = ![0,1,2,8,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel214 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel214 0) = 65 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
