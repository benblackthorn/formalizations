module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel055 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,13,26,17,8,10,-10,-8,-17,-26,-13],
     ![0,-12,-13,-14,-4,6,-6,4,14,13,12],
     ![0,12,13,14,4,-6,6,-4,-14,-13,-12],
     ![0,-13,-26,-17,-8,-10,10,8,17,26,13],
     ![0,3,6,-2,12,-18,18,-12,2,-6,-3],
     ![0,-10,2,-19,-7,-6,6,7,19,-2,10],
     ![0,10,-2,19,7,6,-6,-7,-19,2,-10],
     ![0,-3,-6,2,-12,18,-18,12,-2,6,3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 55: ordered column 72, short triple 0, long set 67. -/
theorem accept055 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 55) (B 55)).det = 0 := by
  have hr : A 55 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 55 = ![1,2,9,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel055 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel055 0) = 63 := by decide
    rw [hw]
    decide

private def kernel056 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,30,-6,2,-12,-26,26,12,-2,6,-30],
     ![0,-4,3,-1,6,13,-13,-6,1,-3,4],
     ![0,4,-3,1,-6,-13,13,6,-1,3,-4],
     ![0,-30,6,-2,12,26,-26,-12,2,-6,30],
     ![0,12,13,3,-18,-17,17,18,-3,-13,-12],
     ![0,-18,30,-10,-6,20,-20,6,10,-30,18],
     ![0,18,-30,10,6,-20,20,-6,-10,30,-18],
     ![0,-12,-13,-3,18,17,-17,-18,3,13,12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 56: ordered column 72, short triple 0, long set 102. -/
theorem accept056 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 56) (B 56)).det = 0 := by
  have hr : A 56 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 56 = ![1,2,9,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel056 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel056 0) = 39 := by decide
    rw [hw]
    decide

private def kernel057 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,12,18,24,8,-8,-24,-18,-12,-6],
     ![0,-3,-6,-9,-1,7,-7,1,9,6,3],
     ![0,3,6,9,1,-7,7,-1,-9,-6,-3],
     ![0,-6,-12,-18,-24,-8,8,24,18,12,6],
     ![0,-13,-4,5,3,1,-1,-3,-5,4,13],
     ![0,14,28,20,12,4,-4,-12,-20,-28,-14],
     ![0,-14,-28,-20,-12,-4,4,12,20,28,14],
     ![0,13,4,-5,-3,-1,1,3,5,-4,-13]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 57: ordered column 72, short triple 0, long set 115. -/
theorem accept057 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 57) (B 57)).det = 0 := by
  have hr : A 57 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 57 = ![1,2,9,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel057 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel057 0) = 45 := by decide
    rw [hw]
    decide

private def kernel058 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,-18,6,-14,10,-10,14,-6,18,-2],
     ![0,10,9,19,-15,28,-28,15,-19,-9,-10],
     ![0,-10,-9,-19,15,-28,28,-15,19,9,10],
     ![0,-2,18,-6,14,-10,10,-14,6,-18,2],
     ![0,-8,17,-13,23,-18,18,-23,13,-17,8],
     ![0,-10,24,-8,26,-6,6,-26,8,-24,10],
     ![0,10,-24,8,-26,6,-6,26,-8,24,-10],
     ![0,8,-17,13,-23,18,-18,23,-13,17,-8]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 58: ordered column 72, short triple 0, long set 122. -/
theorem accept058 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 58) (B 58)).det = 0 := by
  have hr : A 58 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 58 = ![1,2,9,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel058 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel058 0) = 46 := by decide
    rw [hw]
    decide

private def kernel059 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,12,-42,-8,-18,-28,28,18,8,42,-12],
     ![0,-17,-12,-7,9,3,-3,-9,7,12,17],
     ![0,17,12,7,-9,-3,3,9,-7,-12,-17],
     ![0,-12,42,8,18,28,-28,-18,-8,-42,12],
     ![0,-37,-30,-23,-5,13,-13,5,23,30,37],
     ![0,-16,12,18,24,30,-30,-24,-18,-12,16],
     ![0,16,-12,-18,-24,-30,30,24,18,12,-16],
     ![0,37,30,23,5,-13,13,-5,-23,-30,-37]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 59: ordered column 72, short triple 0, long set 149. -/
theorem accept059 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 59) (B 59)).det = 0 := by
  have hr : A 59 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 59 = ![1,2,9,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel059 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel059 0) = 52 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
