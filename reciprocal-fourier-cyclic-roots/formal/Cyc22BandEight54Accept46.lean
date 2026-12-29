module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel230 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-7,-3,-10,-6,-2,2,6,10,3,7],
     ![0,15,8,23,16,-2,2,-16,-23,-8,-15],
     ![0,-3,-17,-9,-12,-4,4,12,9,17,3],
     ![0,-5,12,-4,2,8,-8,-2,4,-12,5],
     ![0,9,-15,5,3,-10,10,-3,-5,15,-9],
     ![0,1,2,3,4,-6,6,-4,-3,-2,-1],
     ![0,-5,1,-4,-9,8,-8,9,4,-1,5],
     ![0,-5,12,-4,2,8,-8,-2,4,-12,5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 230: ordered column 44, short triple 0, long set 27. -/
theorem accept230 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 230) (B 230)).det = 0 := by
  have hr : A 230 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 230 = ![1,2,3,5,1,5,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel230 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel230 0) = 19 := by decide
    rw [hw]
    decide

private def kernel231 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-12,-2,8,-4,-5,5,4,-8,2,12],
     ![0,-1,9,8,-4,-5,5,4,-8,-9,1],
     ![0,-2,-4,-6,3,1,-1,-3,6,4,2],
     ![0,15,-3,-10,5,9,-9,-5,10,3,-15],
     ![0,8,16,2,-23,-15,15,23,-2,-16,-8],
     ![0,-3,-6,2,10,7,-7,-10,-2,6,3],
     ![0,-17,-12,4,9,3,-3,-9,-4,12,17],
     ![0,12,2,-8,4,5,-5,-4,8,-2,-12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 231: ordered column 45, short triple 0, long set 27. -/
theorem accept231 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 231) (B 231)).det = 0 := by
  have hr : A 231 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 231 = ![1,2,3,5,1,6,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel231 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel231 0) = 17 := by decide
    rw [hw]
    decide

private def kernel232 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,3,-5,-2,-10,4,-4,10,2,5,-3],
     ![0,3,6,9,12,4,-4,-12,-9,-6,-3],
     ![0,-5,1,-15,2,-14,14,-2,15,-1,5],
     ![0,-1,-2,8,-4,6,-6,4,-8,2,1],
     ![0,6,1,-4,-9,-3,3,9,4,-1,-6],
     ![0,4,-3,1,5,9,-9,-5,-1,3,-4],
     ![0,-7,-3,1,5,-2,2,-5,-1,3,7],
     ![0,-3,5,2,-1,-4,4,1,-2,-5,3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 232: ordered column 46, short triple 0, long set 27. -/
theorem accept232 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 232) (B 232)).det = 0 := by
  have hr : A 232 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 232 = ![1,2,3,5,2,3,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel232 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel232 0) = 45 := by decide
    rw [hw]
    decide

private def kernel233 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,8,-6,-9,10,-4,4,-10,9,6,-8],
     ![0,-3,16,-9,-1,18,-18,1,9,-16,3],
     ![0,-6,-1,4,-13,14,-14,13,-4,1,6],
     ![0,1,-9,14,4,-28,28,-4,-14,9,-1],
     ![0,-1,-2,8,-4,-16,16,4,-8,2,1],
     ![0,19,-6,2,-1,-15,15,1,-2,6,-19],
     ![0,-19,6,-2,1,15,-15,-1,2,-6,19],
     ![0,1,2,-8,4,16,-16,-4,8,-2,-1]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 233: ordered column 47, short triple 0, long set 27. -/
theorem accept233 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 233) (B 233)).det = 0 := by
  have hr : A 233 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 233 = ![1,2,3,5,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel233 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel233 0) = 27 := by decide
    rw [hw]
    decide

private def kernel234 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-7,-3,-10,-6,-2,2,6,10,3,7],
     ![0,15,8,23,16,-2,2,-16,-23,-8,-15],
     ![0,-3,-17,-9,-12,-4,4,12,9,17,3],
     ![0,-5,12,-4,2,8,-8,-2,4,-12,5],
     ![0,5,-12,4,-2,-8,8,2,-4,12,-5],
     ![0,5,-1,4,9,-8,8,-9,-4,1,-5],
     ![0,-1,-2,-3,-4,6,-6,4,3,2,1],
     ![0,-9,15,-5,-3,10,-10,3,5,-15,9]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 234: ordered column 48, short triple 0, long set 27. -/
theorem accept234 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 234) (B 234)).det = 0 := by
  have hr : A 234 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 234 = ![1,2,3,5,2,4,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel234 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel234 0) = 19 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
