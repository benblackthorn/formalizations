module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel115 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-6,-12,-18,-2,3,-3,2,18,12,6],
     ![0,2,-7,6,19,10,-10,-19,-6,7,-2],
     ![0,-2,7,-6,-19,-10,10,19,6,-7,2],
     ![0,6,12,18,2,-3,3,-2,-18,-12,-6],
     ![0,13,4,6,-14,-12,12,14,-6,-4,-13],
     ![0,26,8,-10,-17,-13,13,17,10,-8,-26],
     ![0,-26,-8,10,17,13,-13,-17,-10,8,26],
     ![0,-13,-4,-6,14,12,-12,-14,6,4,13]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 115: ordered column 86, short triple 0, long set 67. -/
theorem accept115 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 115) (B 115)).det = 0 := by
  have hr : A 115 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 115 = ![1,3,8,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel115 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel115 0) = 44 := by decide
    rw [hw]
    decide

private def kernel116 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-13,18,-17,3,12,-12,-3,17,-18,13],
     ![0,30,-6,-20,10,18,-18,-10,20,6,-30],
     ![0,-30,6,20,-10,-18,18,10,-20,-6,30],
     ![0,13,-18,17,-3,-12,12,3,-17,18,-13],
     ![0,-3,-6,13,-1,-4,4,1,-13,6,3],
     ![0,-6,-12,26,-2,-30,30,2,-26,12,6],
     ![0,6,12,-26,2,30,-30,-2,26,-12,-6],
     ![0,3,6,-13,1,4,-4,-1,13,-6,-3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 116: ordered column 86, short triple 0, long set 102. -/
theorem accept116 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 116) (B 116)).det = 0 := by
  have hr : A 116 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 116 = ![1,3,8,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel116 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel116 0) = 21 := by decide
    rw [hw]
    decide

private def kernel117 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,-3,1,5,-13,13,-5,-1,3,-4],
     ![0,28,12,-4,-20,-14,14,20,4,-12,-28],
     ![0,-28,-12,4,20,14,-14,-20,-4,12,28],
     ![0,-4,3,-1,-5,13,-13,5,1,-3,4],
     ![0,6,1,7,-9,-3,3,9,-7,-1,-6],
     ![0,12,24,-8,-18,-6,6,18,8,-24,-12],
     ![0,-12,-24,8,18,6,-6,-18,-8,24,12],
     ![0,-6,-1,-7,9,3,-3,-9,7,1,6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 117: ordered column 86, short triple 0, long set 115. -/
theorem accept117 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 117) (B 117)).det = 0 := by
  have hr : A 117 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 117 = ![1,3,8,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel117 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel117 0) = 26 := by decide
    rw [hw]
    decide

private def kernel118 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-17,-23,-18,-13,-8,8,13,18,23,17],
     ![0,24,26,6,8,10,-10,-8,-6,-26,-24],
     ![0,-24,-26,-6,-8,-10,10,8,6,26,24],
     ![0,17,23,18,13,8,-8,-13,-18,-23,-17],
     ![0,-9,15,28,19,10,-10,-19,-28,-15,9],
     ![0,-18,-14,-10,-6,-2,2,6,10,14,18],
     ![0,18,14,10,6,2,-2,-6,-10,-14,-18],
     ![0,9,-15,-28,-19,-10,10,19,28,15,-9]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 118: ordered column 86, short triple 0, long set 122. -/
theorem accept118 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 118) (B 118)).det = 0 := by
  have hr : A 118 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 118 = ![1,3,8,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel118 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel118 0) = 38 := by decide
    rw [hw]
    decide

private def kernel119 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,30,5,13,-23,-37,37,23,-13,-5,-30],
     ![0,12,24,-30,-18,16,-16,18,30,-24,-12],
     ![0,-12,-24,30,18,-16,16,-18,-30,24,12],
     ![0,-30,-5,-13,23,37,-37,-23,13,5,30],
     ![0,12,-9,3,-7,-17,17,7,-3,9,-12],
     ![0,-42,-18,28,8,-12,12,-8,-28,18,42],
     ![0,42,18,-28,-8,12,-12,8,28,-18,-42],
     ![0,-12,9,-3,7,17,-17,-7,3,-9,12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 119: ordered column 86, short triple 0, long set 149. -/
theorem accept119 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 119) (B 119)).det = 0 := by
  have hr : A 119 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 119 = ![1,3,8,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel119 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel119 0) = 54 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
