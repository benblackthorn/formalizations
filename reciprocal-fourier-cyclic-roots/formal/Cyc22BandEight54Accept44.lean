module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel220 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-5,-10,7,2,8,-8,-2,-7,10,5],
     ![0,6,12,-4,-9,-3,3,9,4,-12,-6],
     ![0,-10,2,-8,15,-6,6,-15,8,-2,10],
     ![0,9,-4,5,-8,1,-1,8,-5,4,-9],
     ![0,3,6,-2,-10,4,-4,10,2,-6,-3],
     ![0,-8,-16,9,12,4,-4,-12,-9,16,8],
     ![0,15,19,-10,-17,-13,13,17,10,-19,-15],
     ![0,-10,-9,3,15,5,-5,-15,-3,9,10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 220: ordered column 34, short triple 0, long set 27. -/
theorem accept220 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 220) (B 220)).det = 0 := by
  have hr : A 220 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 220 = ![1,2,3,5,0,3,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel220 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel220 0) = 9 := by decide
    rw [hw]
    decide

private def kernel221 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-2,7,-6,-8,-10,10,8,6,-7,2],
     ![0,-2,-4,16,14,1,-1,-14,-16,4,2],
     ![0,7,-8,-1,-16,2,-2,16,1,8,-7],
     ![0,-3,5,-9,10,7,-7,-10,9,-5,3],
     ![0,-17,-1,4,-2,3,-3,2,-4,1,17],
     ![0,-2,-15,-6,25,12,-12,-25,6,15,2],
     ![0,3,-5,9,-10,-7,7,10,-9,5,-3],
     ![0,16,21,-7,-13,-8,8,13,7,-21,-16]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 221: ordered column 35, short triple 0, long set 27. -/
theorem accept221 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 221) (B 221)).det = 0 := by
  have hr : A 221 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 221 = ![1,2,3,5,0,4,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel221 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel221 0) = 49 := by decide
    rw [hw]
    decide

private def kernel222 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,-6,2,-12,-4,4,12,-2,6,3],
     ![0,-3,16,13,10,7,-7,-10,-13,-16,3],
     ![0,-6,-1,-18,-2,-8,8,2,18,1,6],
     ![0,12,-9,3,4,5,-5,-4,-3,9,-12],
     ![0,-1,-13,-3,7,6,-6,-7,3,13,1],
     ![0,7,14,-1,-16,2,-2,16,1,-14,-7],
     ![0,-12,9,-3,-4,-5,5,4,3,-9,12],
     ![0,6,-10,7,13,-3,3,-13,-7,10,-6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 222: ordered column 36, short triple 0, long set 27. -/
theorem accept222 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 222) (B 222)).det = 0 := by
  have hr : A 222 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 222 = ![1,2,3,5,0,5,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel222 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel222 0) = 50 := by decide
    rw [hw]
    decide

private def kernel223 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-15,-8,-1,6,2,-2,-6,1,8,15],
     ![0,18,14,10,-5,-9,9,5,-10,-14,-18],
     ![0,-8,-16,-2,1,4,-4,-1,2,16,8],
     ![0,5,10,-7,-2,3,-3,2,7,-10,-5],
     ![0,4,19,-10,-17,-2,2,17,10,-19,-4],
     ![0,-24,-4,5,14,12,-12,-14,-5,4,24],
     ![0,5,-23,4,9,-8,8,-9,-4,23,-5],
     ![0,15,8,1,-6,-2,2,6,-1,-8,-15]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 223: ordered column 37, short triple 0, long set 27. -/
theorem accept223 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 223) (B 223)).det = 0 := by
  have hr : A 223 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 223 = ![1,2,3,5,0,5,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel223 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel223 0) = 50 := by decide
    rw [hw]
    decide

private def kernel224 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,-2,-3,-4,-5,5,4,3,2,1],
     ![0,-1,9,8,7,6,-6,-7,-8,-9,1],
     ![0,-2,-4,-6,-8,1,-1,8,6,4,2],
     ![0,4,-3,1,5,-2,2,-5,-1,3,-4],
     ![0,2,4,-5,-3,-1,1,3,5,-4,-2],
     ![0,2,-7,6,8,-1,1,-8,-6,7,-2],
     ![0,-1,-2,-3,-4,-5,5,4,3,2,1],
     ![0,-3,5,2,-1,7,-7,1,-2,-5,3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 224: ordered column 38, short triple 0, long set 27. -/
theorem accept224 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 224) (B 224)).det = 0 := by
  have hr : A 224 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 224 = ![1,2,3,5,0,6,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel224 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel224 0) = 46 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
