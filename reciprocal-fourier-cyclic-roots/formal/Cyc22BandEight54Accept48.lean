module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel240 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,1,2,3,-7,-6,6,7,-3,-2,-1],
     ![0,-10,2,3,4,5,-5,-4,-3,-2,10],
     ![0,2,4,-5,-3,-1,1,3,5,-4,-2],
     ![0,7,-8,-1,6,2,-2,-6,1,8,-7],
     ![0,-7,-14,1,16,9,-9,-16,-1,14,7],
     ![0,8,5,-9,-1,7,-7,1,9,-5,-8],
     ![0,-8,-5,9,1,-7,7,-1,-9,5,8],
     ![0,7,14,-1,-16,-9,9,16,1,-14,-7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 240: ordered column 54, short triple 0, long set 27. -/
theorem accept240 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 240) (B 240)).det = 0 := by
  have hr : A 240 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 240 = ![1,2,3,5,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel240 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel240 0) = 40 := by decide
    rw [hw]
    decide

private def kernel241 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-24,-4,16,3,-10,10,-3,-16,4,24],
     ![0,-2,18,5,-19,-10,10,19,-5,-18,2],
     ![0,-4,-8,-1,6,13,-13,-6,1,8,4],
     ![0,30,-6,-20,10,7,-7,-10,20,6,-30],
     ![0,13,4,6,-14,-23,23,14,-6,-4,-13],
     ![0,-10,-9,14,4,-6,6,-4,-14,9,10],
     ![0,10,9,-14,-4,6,-6,4,14,-9,-10],
     ![0,-13,-4,-6,14,23,-23,-14,6,4,13]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 241: ordered column 55, short triple 0, long set 27. -/
theorem accept241 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 241) (B 241)).det = 0 := by
  have hr : A 241 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 241 = ![1,2,3,5,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel241 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel241 0) = 8 := by decide
    rw [hw]
    decide

private def kernel242 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,16,-1,-7,-2,3,-3,2,7,1,-16],
     ![0,-6,-1,-7,9,14,-14,-9,7,1,6],
     ![0,-1,9,-3,-4,-5,5,4,3,-9,1],
     ![0,-9,-7,17,-3,-12,12,3,-17,7,9],
     ![0,-14,5,2,-1,7,-7,1,-2,-5,14],
     ![0,9,7,-6,-8,1,-1,8,6,-7,-9],
     ![0,-9,-7,6,8,-1,1,-8,-6,7,9],
     ![0,14,-5,-2,1,-7,7,-1,2,5,-14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 242: ordered column 56, short triple 0, long set 27. -/
theorem accept242 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 242) (B 242)).det = 0 := by
  have hr : A 242 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 242 = ![1,2,3,5,4,5,6,7] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel242 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel242 0) = 42 := by decide
    rw [hw]
    decide

private def kernel243 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,-2,-3,7,6,-6,-7,3,2,1],
     ![0,10,-2,-3,-4,-5,5,4,3,2,-10],
     ![0,-2,-4,5,3,1,-1,-3,-5,4,2],
     ![0,-7,8,1,-6,-2,2,6,-1,-8,7],
     ![0,-7,8,1,-6,-2,2,6,-1,-8,7],
     ![0,-2,-4,5,3,1,-1,-3,-5,4,2],
     ![0,10,-2,-3,-4,-5,5,4,3,2,-10],
     ![0,-1,-2,-3,7,6,-6,-7,3,2,1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 243: ordered column 57, short triple 0, long set 27. -/
theorem accept243 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 243) (B 243)).det = 0 := by
  have hr : A 243 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 243 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel243 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel243 0) = 27 := by decide
    rw [hw]
    decide

private def kernel244 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-22,16,-23,15,-24,36,-25,24,-4,1,6],
     ![0,-6,-1,4,-2,-8,8,-9,18,-21,17],
     ![11,10,9,-14,18,-27,5,-18,3,2,1],
     ![11,-20,15,-5,8,-1,12,3,-17,18,-24],
     ![-11,24,-18,17,-3,-12,1,-8,5,-15,20],
     ![-11,-1,-2,-3,18,-5,27,-18,14,-9,-10],
     ![0,-17,21,-18,9,-8,8,2,-4,1,6],
     ![22,-6,-1,4,-24,25,-36,24,-15,23,-16]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 244: ordered column 57, short triple 0, long set 64. -/
theorem accept244 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 244) (B 244)).det = 0 := by
  have hr : A 244 = ![0,1,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 244 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel244 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel244 0) = 33 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
