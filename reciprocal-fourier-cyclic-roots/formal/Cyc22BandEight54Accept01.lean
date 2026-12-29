module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel005 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,47,-27,-2,23,-7,7,-23,2,27,-47],
     ![0,4,-36,34,16,-2,2,-16,-34,36,-4],
     ![0,-4,36,-34,-16,2,-2,16,34,-36,4],
     ![0,-47,27,2,-23,7,-7,23,-2,-27,47],
     ![0,-19,-5,-24,23,15,-15,-23,24,5,19],
     ![0,-12,-2,30,18,-16,16,-18,-30,2,12],
     ![0,12,2,-30,-18,16,-16,18,30,-2,-12],
     ![0,19,5,24,-23,-15,15,23,-24,-5,-19]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 5: ordered column 64, short triple 0, long set 115. -/
theorem accept005 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 5) (B 5)).det = 0 := by
  have hr : A 5 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 5 = ![1,2,9,10,1,3,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel005 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel005 0) = 50 := by decide
    rw [hw]
    decide

private def kernel006 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-10,-9,-8,15,16,-16,-15,8,9,10],
     ![0,16,-12,4,20,14,-14,-20,-4,12,-16],
     ![0,-16,12,-4,-20,-14,14,20,4,-12,16],
     ![0,10,9,8,-15,-16,16,15,-8,-9,-10],
     ![0,-10,-9,-8,15,16,-16,-15,8,9,10],
     ![0,18,36,-12,-16,2,-2,16,12,-36,-18],
     ![0,-18,-36,12,16,-2,2,-16,-12,36,18],
     ![0,10,9,8,-15,-16,16,15,-8,-9,-10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 6: ordered column 64, short triple 0, long set 122. -/
theorem accept006 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 6) (B 6)).det = 0 := by
  have hr : A 6 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 6 = ![1,2,9,10,1,3,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel006 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel006 0) = 5 := by decide
    rw [hw]
    decide

private def kernel007 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-5,1,7,-9,19,-19,9,-7,-1,5],
     ![0,30,16,2,-12,-4,4,12,-2,-16,-30],
     ![0,-30,-16,-2,12,4,-4,-12,2,16,30],
     ![0,5,-1,-7,9,-19,19,-9,7,1,-5],
     ![0,-5,45,-15,-9,-3,3,9,15,-45,5],
     ![0,20,-4,16,-8,-10,10,8,-16,4,-20],
     ![0,-20,4,-16,8,10,-10,-8,16,-4,20],
     ![0,5,-45,15,9,3,-3,-9,-15,45,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 7: ordered column 64, short triple 0, long set 149. -/
theorem accept007 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 7) (B 7)).det = 0 := by
  have hr : A 7 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 7 = ![1,2,9,10,1,3,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel007 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel007 0) = 66 := by decide
    rw [hw]
    decide

private def kernel008 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,10,9,-3,-15,-5,5,15,3,-9,-10],
     ![0,-16,34,-4,2,30,-30,-2,4,-34,16],
     ![0,16,-34,4,-2,-30,30,2,-4,34,-16],
     ![0,-10,-9,3,15,5,-5,-15,-3,9,10],
     ![0,32,-13,19,7,-27,27,-7,-19,13,-32],
     ![0,4,-14,12,16,-2,2,-16,-12,14,-4],
     ![0,-4,14,-12,-16,2,-2,16,12,-14,4],
     ![0,-32,13,-19,-7,27,-27,7,19,-13,32]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 8: ordered column 64, short triple 0, long set 156. -/
theorem accept008 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 8) (B 8)).det = 0 := by
  have hr : A 8 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 8 = ![1,2,9,10,1,3,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel008 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel008 0) = 30 := by decide
    rw [hw]
    decide

private def kernel009 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,30,-6,-9,-1,-4,4,1,9,6,-30],
     ![0,-4,-30,10,28,2,-2,-28,-10,30,4],
     ![0,4,30,-10,-28,-2,2,28,10,-30,-4],
     ![0,-30,6,9,1,4,-4,-1,-9,-6,30],
     ![0,-14,16,-9,-1,18,-18,1,9,-16,14],
     ![0,12,2,14,-18,-28,28,18,-14,-2,-12],
     ![0,-12,-2,-14,18,28,-28,-18,14,2,12],
     ![0,14,-16,9,1,-18,18,-1,-9,16,-14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 9: ordered column 64, short triple 0, long set 175. -/
theorem accept009 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 9) (B 9)).det = 0 := by
  have hr : A 9 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 9 = ![1,2,9,10,1,3,8,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel009 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel009 0) = 55 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
