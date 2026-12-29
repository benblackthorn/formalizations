module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel050 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-6,-34,4,-24,-8,8,24,-4,34,6],
     ![0,-8,6,-13,1,-18,18,-1,13,-6,8],
     ![0,8,-6,13,-1,18,-18,1,-13,6,-8],
     ![0,6,34,-4,24,8,-8,-24,4,-34,-6],
     ![0,-24,-26,-17,-41,12,-12,41,17,26,24],
     ![0,-10,24,14,26,-28,28,-26,-14,-24,10],
     ![0,10,-24,-14,-26,28,-28,26,14,24,-10],
     ![0,24,26,17,41,-12,12,-41,-17,-26,-24]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 50: ordered column 71, short triple 0, long set 156. -/
theorem accept050 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 50) (B 50)).det = 0 := by
  have hr : A 50 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 50 = ![1,2,9,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel050 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel050 0) = 52 := by decide
    rw [hw]
    decide

private def kernel051 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,-14,-10,-6,-2,2,6,10,14,-4],
     ![0,9,7,-28,25,-10,10,-25,28,-7,-9],
     ![0,-9,-7,28,-25,10,-10,25,-28,7,9],
     ![0,-4,14,10,6,2,-2,-6,-10,-14,4],
     ![0,-17,-1,4,-13,-8,8,13,-4,1,17],
     ![0,-8,6,-2,12,-18,18,-12,2,-6,8],
     ![0,8,-6,2,-12,18,-18,12,-2,6,-8],
     ![0,17,1,-4,13,8,-8,-13,4,-1,-17]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 51: ordered column 71, short triple 0, long set 175. -/
theorem accept051 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 51) (B 51)).det = 0 := by
  have hr : A 51 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 51 = ![1,2,9,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel051 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel051 0) = 63 := by decide
    rw [hw]
    decide

private def kernel052 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,-3,12,16,-2,2,-16,-12,3,-4],
     ![0,9,-4,-6,-8,-10,10,8,6,4,-9],
     ![0,-9,4,6,8,10,-10,-8,-6,-4,9],
     ![0,-4,3,-12,-16,2,-2,16,12,-3,4],
     ![0,-5,-10,7,2,-3,3,-2,-7,10,5],
     ![0,-9,4,6,8,10,-10,-8,-6,-4,9],
     ![0,9,-4,-6,-8,-10,10,8,6,4,-9],
     ![0,5,10,-7,-2,3,-3,2,7,-10,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 52: ordered column 72, short triple 0, long set 27. -/
theorem accept052 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 52) (B 52)).det = 0 := by
  have hr : A 52 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 52 = ![1,2,9,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel052 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel052 0) = 46 := by decide
    rw [hw]
    decide

private def kernel053 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-5,-10,-15,-9,-3,3,9,15,10,5],
     ![0,8,5,2,10,7,-7,-10,-2,-5,-8],
     ![0,-8,-5,-2,-10,-7,7,10,2,5,8],
     ![0,5,10,15,9,3,-3,-9,-15,-10,-5],
     ![0,-13,-4,5,-8,-10,10,8,-5,4,13],
     ![0,3,17,20,12,4,-4,-12,-20,-17,-3],
     ![0,-3,-17,-20,-12,-4,4,12,20,17,3],
     ![0,13,4,-5,8,10,-10,-8,5,-4,-13]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 53: ordered column 72, short triple 0, long set 47. -/
theorem accept053 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 53) (B 53)).det = 0 := by
  have hr : A 53 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 53 = ![1,2,9,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel053 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel053 0) = 17 := by decide
    rw [hw]
    decide

private def kernel054 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,-18,6,8,-1,1,-8,-6,18,-2],
     ![0,21,-2,-3,-4,-5,5,4,3,2,-21],
     ![0,-21,2,3,4,5,-5,-4,-3,-2,21],
     ![0,-2,18,-6,-8,1,-1,8,6,-18,2],
     ![0,3,17,-2,-10,-18,18,10,2,-17,-3],
     ![0,12,13,-8,-18,-17,17,18,8,-13,-12],
     ![0,-12,-13,8,18,17,-17,-18,-8,13,12],
     ![0,-3,-17,2,10,18,-18,-10,-2,17,3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 54: ordered column 72, short triple 0, long set 60. -/
theorem accept054 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 54) (B 54)).det = 0 := by
  have hr : A 54 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 54 = ![1,2,9,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel054 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel054 0) = 54 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
