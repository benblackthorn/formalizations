module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel035 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-3,5,2,21,-4,4,-21,-2,-5,3],
     ![0,7,3,-12,-5,-9,9,5,12,-3,-7],
     ![0,-7,-3,12,5,9,-9,-5,-12,3,7],
     ![0,3,-5,-2,-21,4,-4,21,2,5,-3],
     ![0,-9,15,-5,8,-1,1,-8,5,-15,9],
     ![0,-16,12,-15,2,8,-8,-2,15,-12,16],
     ![0,16,-12,15,-2,-8,8,2,-15,12,-16],
     ![0,9,-15,5,-8,1,-1,8,-5,15,-9]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 35: ordered column 70, short triple 0, long set 67. -/
theorem accept035 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 35) (B 35)).det = 0 := by
  have hr : A 35 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 35 = ![1,2,9,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel035 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel035 0) = 63 := by decide
    rw [hw]
    decide

private def kernel036 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-12,20,8,18,6,-6,-18,-8,-20,12],
     ![0,17,-10,-4,13,-14,14,-13,4,10,-17],
     ![0,-17,10,4,-13,14,-14,13,-4,-10,17],
     ![0,12,-20,-8,-18,-6,6,18,8,20,-12],
     ![0,-3,-28,2,-1,-4,4,1,-2,28,3],
     ![0,2,26,6,8,32,-32,-8,-6,-26,-2],
     ![0,-2,-26,-6,-8,-32,32,8,6,26,2],
     ![0,3,28,-2,1,4,-4,-1,2,-28,-3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 36: ordered column 70, short triple 0, long set 102. -/
theorem accept036 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 36) (B 36)).det = 0 := by
  have hr : A 36 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 36 = ![1,2,9,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel036 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel036 0) = 20 := by decide
    rw [hw]
    decide

private def kernel037 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-42,4,6,8,10,-10,-8,-6,-4,42],
     ![0,-12,31,19,-4,6,-6,4,-19,-31,12],
     ![0,12,-31,-19,4,-6,6,-4,19,31,-12],
     ![0,42,-4,-6,-8,-10,10,8,6,4,-42],
     ![0,-16,-21,-15,24,30,-30,-24,15,21,16],
     ![0,-4,14,10,28,24,-24,-28,-10,-14,4],
     ![0,4,-14,-10,-28,-24,24,28,10,14,-4],
     ![0,16,21,15,-24,-30,30,24,-15,-21,-16]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 37: ordered column 70, short triple 0, long set 115. -/
theorem accept037 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 37) (B 37)).det = 0 := by
  have hr : A 37 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 37 = ![1,2,9,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel037 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel037 0) = 38 := by decide
    rw [hw]
    decide

private def kernel038 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,8,-28,24,10,-4,4,-10,-24,28,-8],
     ![0,-15,14,-23,6,-20,20,-6,23,-14,15],
     ![0,15,-14,23,-6,20,-20,6,-23,14,-15],
     ![0,-8,28,-24,-10,4,-4,10,24,-28,8],
     ![0,-9,4,-5,8,10,-10,-8,5,-4,9],
     ![0,28,-32,18,-20,-14,14,20,-18,32,-28],
     ![0,-28,32,-18,20,14,-14,-20,18,-32,28],
     ![0,9,-4,5,-8,-10,10,8,-5,4,-9]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 38: ordered column 70, short triple 0, long set 122. -/
theorem accept038 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 38) (B 38)).det = 0 := by
  have hr : A 38 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 38 = ![1,2,9,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel038 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel038 0) = 29 := by decide
    rw [hw]
    decide

private def kernel039 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,26,-14,34,16,-24,24,-16,-34,14,-26],
     ![0,9,-4,27,3,-10,10,-3,-27,4,-9],
     ![0,-9,4,-27,-3,10,-10,3,27,-4,9],
     ![0,-26,14,-34,-16,24,-24,16,34,-14,26],
     ![0,1,24,-19,15,16,-16,-15,19,-24,-1],
     ![0,-8,28,-2,12,4,-4,-12,2,-28,8],
     ![0,8,-28,2,-12,-4,4,12,-2,28,-8],
     ![0,-1,-24,19,-15,-16,16,15,-19,24,1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 39: ordered column 70, short triple 0, long set 149. -/
theorem accept039 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 39) (B 39)).det = 0 := by
  have hr : A 39 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 39 = ![1,2,9,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel039 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel039 0) = 21 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
