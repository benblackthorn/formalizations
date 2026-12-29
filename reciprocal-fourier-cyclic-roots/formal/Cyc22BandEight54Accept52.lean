module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel260 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![-22,8,-6,2,-12,40,26,-10,-2,-16,-8],
     ![-11,18,-19,-1,-27,-9,-2,5,12,8,26],
     ![-11,26,8,12,5,-2,-9,-27,-1,-19,18],
     ![-22,-8,-16,-2,-10,26,40,-12,2,-6,8],
     ![11,-34,9,-3,29,-5,16,-7,-8,2,-10],
     ![0,-16,-10,-4,2,-14,14,-2,4,10,16],
     ![0,16,10,4,-2,14,-14,2,-4,-10,-16],
     ![11,-10,2,-8,-7,16,-5,29,-3,9,-34]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 260: ordered column 71, short triple 1, long set 269. -/
theorem accept260 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 260) (B 260)).det = 0 := by
  have hr : A 260 = ![1,3,4,5,9,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 260 = ![1,2,9,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel260 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel260 0) = 59 := by decide
    rw [hw]
    decide

private def kernel261 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,12,-4,2,8,-8,-2,4,-12,-6],
     ![0,-14,-6,-9,-1,7,15,12,-2,-5,3],
     ![0,3,-5,-2,12,15,7,-1,-9,-6,-14],
     ![0,-6,-12,4,-2,-8,8,2,-4,12,6],
     ![0,-2,-4,5,3,1,-1,8,6,-7,-9],
     ![0,-8,6,20,12,4,-4,-12,2,-6,-14],
     ![0,-14,-6,2,-12,-4,4,12,20,6,-8],
     ![0,-9,-7,6,8,-1,1,3,5,-4,-2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 261: ordered column 72, short triple 1, long set 424. -/
theorem accept261 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 261) (B 261)).det = 0 := by
  have hr : A 261 = ![3,4,7,9,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 261 = ![1,2,9,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel261 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel261 0) = 19 := by decide
    rw [hw]
    decide

private def kernel262 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-12,-2,-14,-4,6,-6,4,14,2,12],
     ![11,-5,1,7,2,19,14,-13,-7,-23,-6],
     ![11,-6,-23,-7,-13,14,19,2,7,1,-5],
     ![0,12,2,14,4,-6,6,-4,-14,-2,-12],
     ![11,15,-3,1,-6,-13,2,-5,-1,3,-4],
     ![22,-6,10,4,-2,14,-14,-20,-4,-10,6],
     ![22,6,-10,-4,-20,-14,14,-2,4,10,-6],
     ![11,-4,3,-1,-5,2,-13,-6,1,-3,15]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 262: ordered column 72, short triple 1, long set 431. -/
theorem accept262 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 262) (B 262)).det = 0 := by
  have hr : A 262 = ![3,5,6,9,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 262 = ![1,2,9,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel262 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel262 0) = 13 := by decide
    rw [hw]
    decide

private def kernel263 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,9,8,7,-5,5,-7,-8,-9,1],
     ![0,-16,1,7,-9,-14,14,9,-7,-1,16],
     ![0,16,-1,-7,9,14,-14,-9,7,1,-16],
     ![0,1,-9,-8,-7,5,-5,7,8,9,-1],
     ![0,3,-5,-2,1,4,-4,-1,2,5,-3],
     ![0,-4,3,10,-5,2,-2,5,-10,-3,4],
     ![0,-6,-1,-7,-2,-8,8,2,7,1,6],
     ![0,7,3,-1,6,2,-2,-6,1,-3,-7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 263: ordered column 73, short triple 0, long set 27. -/
theorem accept263 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 263) (B 263)).det = 0 := by
  have hr : A 263 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 263 = ![1,2,9,10,2,5,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel263 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel263 0) = 16 := by decide
    rw [hw]
    decide

private def kernel264 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,1,35,14,-29,-6,6,-26,-25,9,21],
     ![0,16,-1,-29,-13,3,-14,-9,18,23,6],
     ![0,6,23,18,-9,-14,3,-13,-29,-1,16],
     ![0,21,9,-25,-26,6,-6,-29,14,35,1],
     ![11,3,-38,-13,12,4,-4,10,35,5,-25],
     ![11,-5,-21,-4,13,8,-8,9,26,-12,-17],
     ![11,-17,-12,26,9,-8,8,13,-4,-21,-5],
     ![11,-25,5,35,10,-4,4,12,-13,-38,3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 264: ordered column 74, short triple 1, long set 402. -/
theorem accept264 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 264) (B 264)).det = 0 := by
  have hr : A 264 = ![2,6,7,8,10,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 264 = ![1,2,9,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel264 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel264 0) = 52 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
