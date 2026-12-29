module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel000 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,13,-7,17,19,-1,1,-19,-17,7,-13],
     ![0,21,-13,-14,-4,-5,5,4,14,13,-21],
     ![0,-21,13,14,4,5,-5,-4,-14,-13,21],
     ![0,-13,7,-17,-19,1,-1,19,17,-7,13],
     ![0,2,4,-16,-3,-1,1,3,16,-4,-2],
     ![0,25,6,-2,-10,-7,7,10,2,-6,-25],
     ![0,-25,-6,2,10,7,-7,-10,-2,6,25],
     ![0,-2,-4,16,3,1,-1,-3,-16,4,2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 0: ordered column 64, short triple 0, long set 27. -/
theorem accept000 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 0) (B 0)).det = 0 := by
  have hr : A 0 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 0 = ![1,2,9,10,1,3,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel000 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel000 0) = 25 := by decide
    rw [hw]
    decide

private def kernel001 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,14,17,9,-10,4,-4,10,-9,-17,-14],
     ![0,-18,-14,1,5,9,-9,-5,-1,14,18],
     ![0,18,14,-1,-5,-9,9,5,1,-14,-18],
     ![0,-14,-17,-9,10,-4,4,-10,9,17,14],
     ![0,-8,-5,-13,1,4,-4,-1,13,5,8],
     ![0,-1,-13,8,18,6,-6,-18,-8,13,1],
     ![0,1,13,-8,-18,-6,6,18,8,-13,-1],
     ![0,8,5,13,-1,-4,4,1,-13,-5,-8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 1: ordered column 64, short triple 0, long set 47. -/
theorem accept001 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 1) (B 1)).det = 0 := by
  have hr : A 1 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 1 = ![1,2,9,10,1,3,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel001 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel001 0) = 66 := by decide
    rw [hw]
    decide

private def kernel002 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,1,-9,3,-7,16,-16,7,-3,9,-1],
     ![0,16,-1,-7,-2,14,-14,2,7,1,-16],
     ![0,-16,1,7,2,-14,14,-2,-7,-1,16],
     ![0,-1,9,-3,7,-16,16,-7,3,-9,1],
     ![0,-10,13,3,15,-17,17,-15,-3,-13,10],
     ![0,-15,-8,10,-5,2,-2,5,-10,8,15],
     ![0,15,8,-10,5,-2,2,-5,10,-8,-15],
     ![0,10,-13,-3,-15,17,-17,15,3,13,-10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 2: ordered column 64, short triple 0, long set 60. -/
theorem accept002 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 2) (B 2)).det = 0 := by
  have hr : A 2 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 2 = ![1,2,9,10,1,3,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel002 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel002 0) = 30 := by decide
    rw [hw]
    decide

private def kernel003 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-10,-20,14,15,5,-5,-15,-14,20,10],
     ![0,16,10,4,-24,-19,19,24,-4,-10,-16],
     ![0,-16,-10,-4,24,19,-19,-24,4,10,16],
     ![0,10,20,-14,-15,-5,5,15,14,-20,-10],
     ![0,-10,13,3,4,5,-5,-4,-3,-13,10],
     ![0,-4,-19,10,6,-9,9,-6,-10,19,4],
     ![0,4,19,-10,-6,9,-9,6,10,-19,-4],
     ![0,10,-13,-3,-4,-5,5,4,3,13,-10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 3: ordered column 64, short triple 0, long set 67. -/
theorem accept003 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 3) (B 3)).det = 0 := by
  have hr : A 3 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 3 = ![1,2,9,10,1,3,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel003 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel003 0) = 52 := by decide
    rw [hw]
    decide

private def kernel004 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-7,19,12,5,-2,2,-5,-12,-19,7],
     ![0,-2,18,-28,-8,34,-34,8,28,-18,2],
     ![0,2,-18,28,8,-34,34,-8,-28,18,-2],
     ![0,7,-19,-12,-5,2,-2,5,12,19,-7],
     ![0,15,-25,12,-17,-2,2,17,-12,25,-15],
     ![0,28,-10,-4,24,-14,14,-24,4,10,-28],
     ![0,-28,10,4,-24,14,-14,24,-4,-10,28],
     ![0,-15,25,-12,17,2,-2,-17,12,-25,15]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 4: ordered column 64, short triple 0, long set 102. -/
theorem accept004 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 4) (B 4)).det = 0 := by
  have hr : A 4 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 4 = ![1,2,9,10,1,3,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel004 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel004 0) = 52 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
