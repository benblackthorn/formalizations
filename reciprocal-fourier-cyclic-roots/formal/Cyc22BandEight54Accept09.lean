module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel045 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-5,-10,-4,2,-14,14,-2,4,10,5],
     ![0,-3,5,13,-1,-15,15,1,-13,-5,3],
     ![0,3,-5,-13,1,15,-15,-1,13,5,-3],
     ![0,5,10,4,-2,14,-14,2,-4,-10,-5],
     ![0,13,4,-5,19,-1,1,-19,5,-4,-13],
     ![0,10,-24,-3,-4,-5,5,4,3,24,-10],
     ![0,-10,24,3,4,5,-5,-4,-3,-24,10],
     ![0,-13,-4,5,-19,1,-1,19,-5,4,13]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 45: ordered column 71, short triple 0, long set 67. -/
theorem accept045 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 45) (B 45)).det = 0 := by
  have hr : A 45 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 45 = ![1,2,9,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel045 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel045 0) = 23 := by decide
    rw [hw]
    decide

private def kernel046 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-20,-18,6,8,32,-32,-8,-6,18,20],
     ![0,10,31,8,18,6,-6,-18,-8,-31,-10],
     ![0,-10,-31,-8,-18,-6,6,18,8,31,10],
     ![0,20,18,-6,-8,-32,32,8,6,-18,-20],
     ![0,-14,-17,24,10,18,-18,-10,-24,17,14],
     ![0,18,14,10,28,-20,20,-28,-10,-14,-18],
     ![0,-18,-14,-10,-28,20,-20,28,10,14,18],
     ![0,14,17,-24,-10,-18,18,10,24,-17,-14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 46: ordered column 71, short triple 0, long set 102. -/
theorem accept046 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 46) (B 46)).det = 0 := by
  have hr : A 46 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 46 = ![1,2,9,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel046 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel046 0) = 6 := by decide
    rw [hw]
    decide

private def kernel047 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-4,-8,10,6,24,-24,-6,-10,8,4],
     ![0,-9,4,6,8,10,-10,-8,-6,-4,9],
     ![0,9,-4,-6,-8,-10,10,8,6,4,-9],
     ![0,4,8,-10,-6,-24,24,6,10,-8,-4],
     ![0,-5,12,-4,2,-14,14,-2,4,-12,5],
     ![0,30,16,2,-12,-4,4,12,-2,-16,-30],
     ![0,-30,-16,-2,12,4,-4,-12,2,16,30],
     ![0,5,-12,4,-2,14,-14,2,-4,12,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 47: ordered column 71, short triple 0, long set 115. -/
theorem accept047 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 47) (B 47)).det = 0 := by
  have hr : A 47 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 47 = ![1,2,9,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel047 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel047 0) = 37 := by decide
    rw [hw]
    decide

private def kernel048 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,28,12,-4,2,8,-8,-2,4,-12,-28],
     ![0,30,-6,-31,10,18,-18,-10,31,6,-30],
     ![0,-30,6,31,-10,-18,18,10,-31,-6,30],
     ![0,-28,-12,4,-2,-8,8,2,-4,12,28],
     ![0,-20,4,17,-14,-12,12,14,-17,-4,20],
     ![0,-12,-2,8,18,6,-6,-18,-8,2,12],
     ![0,12,2,-8,-18,-6,6,18,8,-2,-12],
     ![0,20,-4,-17,14,12,-12,-14,17,4,-20]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 48: ordered column 71, short triple 0, long set 122. -/
theorem accept048 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 48) (B 48)).det = 0 := by
  have hr : A 48 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 48 = ![1,2,9,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel048 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel048 0) = 21 := by decide
    rw [hw]
    decide

private def kernel049 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-8,-16,20,-10,4,-4,10,-20,16,8],
     ![0,-7,-14,34,-28,31,-31,28,-34,14,7],
     ![0,7,14,-34,28,-31,31,-28,34,-14,-7],
     ![0,8,16,-20,10,-4,4,-10,20,-16,-8],
     ![0,1,2,-30,26,5,-5,-26,30,-2,-1],
     ![0,16,-12,26,-24,14,-14,24,-26,12,-16],
     ![0,-16,12,-26,24,-14,14,-24,26,-12,16],
     ![0,-1,-2,30,-26,-5,5,26,-30,2,1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 49: ordered column 71, short triple 0, long set 149. -/
theorem accept049 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 49) (B 49)).det = 0 := by
  have hr : A 49 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 49 = ![1,2,9,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel049 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel049 0) = 31 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
