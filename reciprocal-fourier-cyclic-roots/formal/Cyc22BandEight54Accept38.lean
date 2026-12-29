module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel190 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![22,-17,-12,15,-2,-19,8,24,-15,-21,17],
     ![-11,-24,7,16,3,-10,-1,-3,-5,15,13],
     ![11,25,-5,-13,1,4,-4,10,13,-17,-25],
     ![-22,16,10,-18,-2,25,-3,-31,7,23,-5],
     ![-22,-17,21,15,-24,-8,19,2,-15,12,17],
     ![22,5,-23,-7,31,3,-25,2,18,-10,-16],
     ![-11,25,17,-13,-10,4,-4,-1,13,5,-25],
     ![11,-13,-15,5,3,1,10,-3,-16,-7,24]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 190: ordered column 4, short triple 0, long set 178. -/
theorem accept190 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 190) (B 190)).det = 0 := by
  have hr : A 190 = ![0,4,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 190 = ![0,1,2,8,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel190 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel190 0) = 21 := by decide
    rw [hw]
    decide

private def kernel191 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,8,5,2,10,-15,15,-10,-2,-5,-8],
     ![0,-12,-13,-3,-4,6,-6,4,3,13,12],
     ![0,18,3,10,-16,2,-2,16,-10,-3,-18],
     ![0,-14,5,-9,10,7,-7,-10,9,-5,14],
     ![0,4,8,1,-6,9,-9,6,-1,-8,-4],
     ![0,5,10,-7,-2,-19,19,2,7,-10,-5],
     ![0,9,-15,16,-8,12,-12,8,-16,15,-9],
     ![0,-18,-3,-10,16,-2,2,-16,10,3,18]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 191: ordered column 5, short triple 0, long set 27. -/
theorem accept191 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 191) (B 191)).det = 0 := by
  have hr : A 191 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 191 = ![0,1,2,8,0,4,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel191 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel191 0) = 16 := by decide
    rw [hw]
    decide

private def kernel192 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,1,2,3,-7,16,-16,7,-3,-2,-1],
     ![0,4,-3,-10,5,-2,2,-5,10,3,-4],
     ![0,-6,10,-7,9,-8,8,-9,7,-10,6],
     ![0,1,-9,14,-7,-6,6,7,-14,9,-1],
     ![0,8,-6,2,-1,7,-7,1,-2,6,-8],
     ![0,-1,-2,8,-15,17,-17,15,-8,2,1],
     ![0,-14,16,-9,10,-15,15,-10,9,-16,14],
     ![0,7,-8,-1,6,-9,9,-6,1,8,-7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 192: ordered column 6, short triple 0, long set 27. -/
theorem accept192 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 192) (B 192)).det = 0 := by
  have hr : A 192 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 192 = ![0,1,2,8,0,5,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel192 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel192 0) = 54 := by decide
    rw [hw]
    decide

private def kernel193 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-6,-1,4,9,-8,8,-9,-4,1,6],
     ![0,-2,7,5,-19,-10,10,19,-5,-7,2],
     ![0,-8,-16,9,12,15,-15,-12,-9,16,8],
     ![0,16,10,-18,-2,3,-3,2,18,-10,-16],
     ![0,-10,2,-8,15,5,-5,-15,8,-2,10],
     ![0,16,10,-18,-2,3,-3,2,18,-10,-16],
     ![0,4,-3,12,-6,-13,13,6,-12,3,-4],
     ![0,-10,-9,14,-7,5,-5,7,-14,9,10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 193: ordered column 7, short triple 0, long set 27. -/
theorem accept193 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 193) (B 193)).det = 0 := by
  have hr : A 193 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 193 = ![0,1,2,8,0,5,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel193 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel193 0) = 46 := by decide
    rw [hw]
    decide

private def kernel194 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-7,8,1,-6,-2,2,6,-1,-8,7],
     ![0,-17,-1,15,-2,-8,8,2,-15,1,17],
     ![0,9,7,-6,-8,1,-1,8,6,-7,-9],
     ![0,15,-14,-10,16,9,-9,-16,10,14,-15],
     ![0,-16,1,7,2,-3,3,-2,-7,-1,16],
     ![0,6,1,7,-9,-14,14,9,-7,-1,-6],
     ![0,8,-6,-9,10,7,-7,-10,9,6,-8],
     ![0,2,4,-5,-3,10,-10,3,5,-4,-2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 194: ordered column 8, short triple 0, long set 27. -/
theorem accept194 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 194) (B 194)).det = 0 := by
  have hr : A 194 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 194 = ![0,1,2,8,0,6,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel194 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel194 0) = 15 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
