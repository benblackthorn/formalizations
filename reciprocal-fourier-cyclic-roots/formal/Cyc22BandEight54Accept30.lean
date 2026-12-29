module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel150 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,28,-10,-37,2,30,-30,-2,37,10,-28],
     ![0,9,-4,5,-30,12,-12,30,-5,4,-9],
     ![0,-9,4,-5,30,-12,12,-30,5,-4,9],
     ![0,-28,10,37,-2,-30,30,2,-37,-10,28],
     ![0,-20,-18,6,-3,-12,12,3,-6,18,20],
     ![0,30,-28,-20,21,51,-51,-21,20,28,-30],
     ![0,-30,28,20,-21,-51,51,21,-20,-28,30],
     ![0,20,18,-6,3,12,-12,-3,6,-18,-20]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 150: ordered column 91, short triple 0, long set 156. -/
theorem accept150 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 150) (B 150)).det = 0 := by
  have hr : A 150 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 150 = ![1,3,8,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel150 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel150 0) = 4 := by decide
    rw [hw]
    decide

private def kernel151 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,18,-8,-23,17,24,-24,-17,23,8,-18],
     ![0,5,-12,15,-2,-19,19,2,-15,12,-5],
     ![0,-5,12,-15,2,19,-19,-2,15,-12,5],
     ![0,-18,8,23,-17,-24,24,17,-23,-8,18],
     ![0,-16,1,18,-9,-14,14,9,-18,-1,16],
     ![0,35,4,-38,8,32,-32,-8,38,-4,-35],
     ![0,-35,-4,38,-8,-32,32,8,-38,4,35],
     ![0,16,-1,-18,9,14,-14,-9,18,1,-16]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 151: ordered column 91, short triple 0, long set 175. -/
theorem accept151 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 151) (B 151)).det = 0 := by
  have hr : A 151 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 151 = ![1,3,8,10,2,5,6,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel151 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel151 0) = 30 := by decide
    rw [hw]
    decide

private def kernel152 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,8,-6,24,-1,7,-7,1,-24,6,-8],
     ![0,-21,2,-8,4,5,-5,-4,8,-2,21],
     ![0,21,-2,8,-4,-5,5,4,-8,2,-21],
     ![0,-8,6,-24,1,-7,7,-1,24,-6,8],
     ![0,9,-4,-6,-19,-21,21,19,6,4,-9],
     ![0,-15,25,10,6,13,-13,-6,-10,-25,15],
     ![0,15,-25,-10,-6,-13,13,6,10,25,-15],
     ![0,-9,4,6,19,21,-21,-19,-6,-4,9]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 152: ordered column 93, short triple 0, long set 27. -/
theorem accept152 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 152) (B 152)).det = 0 := by
  have hr : A 152 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 152 = ![1,3,8,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel152 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel152 0) = 43 := by decide
    rw [hw]
    decide

private def kernel153 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,1,2,14,-7,5,-5,7,-14,-2,-1],
     ![0,-4,3,-1,-5,-9,9,5,1,-3,4],
     ![0,4,-3,1,5,9,-9,-5,-1,3,-4],
     ![0,-1,-2,-14,7,-5,5,-7,14,2,1],
     ![0,-3,5,2,10,-4,4,-10,-2,-5,3],
     ![0,-6,-1,-7,-2,-8,8,2,7,1,6],
     ![0,6,1,7,2,8,-8,-2,-7,-1,-6],
     ![0,3,-5,-2,-10,4,-4,10,2,5,-3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 153: ordered column 93, short triple 0, long set 47. -/
theorem accept153 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 153) (B 153)).det = 0 := by
  have hr : A 153 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 153 = ![1,3,8,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel153 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel153 0) = 19 := by decide
    rw [hw]
    decide

private def kernel154 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-7,19,-21,5,-2,2,-5,21,-19,7],
     ![0,28,-10,7,-9,-14,14,9,-7,10,-28],
     ![0,-28,10,-7,9,14,-14,-9,7,-10,28],
     ![0,7,-19,21,-5,2,-2,5,-21,19,-7],
     ![0,-12,9,-3,18,-5,5,-18,3,-9,12],
     ![0,-2,-4,-6,3,-21,21,-3,6,4,2],
     ![0,2,4,6,-3,21,-21,3,-6,-4,-2],
     ![0,12,-9,3,-18,5,-5,18,-3,9,-12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 154: ordered column 93, short triple 0, long set 60. -/
theorem accept154 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 154) (B 154)).det = 0 := by
  have hr : A 154 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 154 = ![1,3,8,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel154 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel154 0) = 2 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
