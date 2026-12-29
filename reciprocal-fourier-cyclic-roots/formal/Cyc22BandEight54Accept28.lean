module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel140 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,7,-30,76,-93,68,-68,93,-76,30,-7],
     ![0,-6,-12,26,-24,25,-25,24,-26,12,6],
     ![0,6,12,-26,24,-25,25,-24,26,-12,-6],
     ![0,-7,30,-76,93,-68,68,-93,76,-30,7],
     ![0,-6,-23,70,-68,25,-25,68,-70,23,6],
     ![0,-63,50,-24,56,-106,106,-56,24,-50,63],
     ![0,63,-50,24,-56,106,-106,56,-24,50,-63],
     ![0,6,23,-70,68,-25,25,-68,70,-23,-6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 140: ordered column 90, short triple 0, long set 156. -/
theorem accept140 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 140) (B 140)).det = 0 := by
  have hr : A 140 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 140 = ![1,3,8,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel140 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel140 0) = 17 := by decide
    rw [hw]
    decide

private def kernel141 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-23,53,-58,51,-60,60,-51,58,-53,23],
     ![0,-40,52,-43,60,-101,101,-60,43,-52,40],
     ![0,40,-52,43,-60,101,-101,60,-43,52,-40],
     ![0,23,-53,58,-51,60,-60,51,-58,53,-23],
     ![0,26,-58,78,-83,86,-86,83,-78,58,-26],
     ![0,31,-26,-6,-8,67,-67,8,6,26,-31],
     ![0,-31,26,6,8,-67,67,-8,-6,-26,31],
     ![0,-26,58,-78,83,-86,86,-83,78,-58,26]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 141: ordered column 90, short triple 0, long set 175. -/
theorem accept141 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 141) (B 141)).det = 0 := by
  have hr : A 141 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 141 = ![1,3,8,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel141 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel141 0) = 5 := by decide
    rw [hw]
    decide

private def kernel142 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,5,10,15,-2,14,-14,2,-15,-10,-5],
     ![0,2,-7,-5,-3,-12,12,3,5,7,-2],
     ![0,-2,7,5,3,12,-12,-3,-5,-7,2],
     ![0,-5,-10,-15,2,-14,14,-2,15,10,5],
     ![0,-13,7,-6,-8,1,-1,8,6,-7,13],
     ![0,14,6,20,12,-7,7,-12,-20,-6,-14],
     ![0,-14,-6,-20,-12,7,-7,12,20,6,14],
     ![0,13,-7,6,8,-1,1,-8,-6,7,-13]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 142: ordered column 91, short triple 0, long set 27. -/
theorem accept142 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 142) (B 142)).det = 0 := by
  have hr : A 142 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 142 = ![1,3,8,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel142 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel142 0) = 16 := by decide
    rw [hw]
    decide

private def kernel143 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-9,4,-16,8,-23,23,-8,16,-4,9],
     ![0,3,6,9,-10,4,-4,10,-9,-6,-3],
     ![0,-3,-6,-9,10,-4,4,-10,9,6,3],
     ![0,9,-4,16,-8,23,-23,8,-16,4,-9],
     ![0,-3,-6,-9,10,-4,4,-10,9,6,3],
     ![0,-1,9,8,18,6,-6,-18,-8,-9,1],
     ![0,1,-9,-8,-18,-6,6,18,8,9,-1],
     ![0,3,6,9,-10,4,-4,10,-9,-6,-3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 143: ordered column 91, short triple 0, long set 47. -/
theorem accept143 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 143) (B 143)).det = 0 := by
  have hr : A 143 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 143 = ![1,3,8,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel143 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel143 0) = 9 := by decide
    rw [hw]
    decide

private def kernel144 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,-6,2,-12,-4,4,12,-2,6,3],
     ![0,1,13,3,-7,-6,6,7,-3,-13,-1],
     ![0,-1,-13,-3,7,6,-6,-7,3,13,1],
     ![0,3,6,-2,12,4,-4,-12,2,-6,-3],
     ![0,10,9,-14,7,-5,5,-7,14,-9,-10],
     ![0,7,3,-12,-5,-9,9,5,12,-3,-7],
     ![0,-7,-3,12,5,9,-9,-5,-12,3,7],
     ![0,-10,-9,14,-7,5,-5,7,-14,9,10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 144: ordered column 91, short triple 0, long set 60. -/
theorem accept144 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 144) (B 144)).det = 0 := by
  have hr : A 144 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 144 = ![1,3,8,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel144 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel144 0) = 50 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
