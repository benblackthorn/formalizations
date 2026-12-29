module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel040 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-8,28,-2,-10,26,-26,10,2,-28,8],
     ![0,4,-3,12,5,-2,2,-5,-12,3,-4],
     ![0,-4,3,-12,-5,2,-2,5,12,-3,4],
     ![0,8,-28,2,10,-26,26,-10,-2,28,-8],
     ![0,20,-15,16,3,-10,10,-3,-16,15,-20],
     ![0,-6,10,4,-2,14,-14,2,-4,-10,6],
     ![0,6,-10,-4,2,-14,14,-2,4,10,-6],
     ![0,-20,15,-16,-3,10,-10,3,16,-15,20]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 40: ordered column 70, short triple 0, long set 156. -/
theorem accept040 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 40) (B 40)).det = 0 := by
  have hr : A 40 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 40 = ![1,2,9,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel040 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel040 0) = 63 := by decide
    rw [hw]
    decide

private def kernel041 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-2,18,-6,14,-10,10,-14,6,-18,2],
     ![0,1,-9,14,-7,16,-16,7,-14,9,-1],
     ![0,-1,9,-14,7,-16,16,-7,14,-9,1],
     ![0,2,-18,6,-14,10,-10,14,-6,18,-2],
     ![0,5,-1,4,9,-8,8,-9,-4,1,-5],
     ![0,4,8,-10,16,-24,24,-16,10,-8,-4],
     ![0,-4,-8,10,-16,24,-24,16,-10,8,4],
     ![0,-5,1,-4,-9,8,-8,9,4,-1,5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 41: ordered column 70, short triple 0, long set 175. -/
theorem accept041 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 41) (B 41)).det = 0 := by
  have hr : A 41 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 41 = ![1,2,9,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel041 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel041 0) = 21 := by decide
    rw [hw]
    decide

private def kernel042 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,1,13,14,15,16,-16,-15,-14,-13,-1],
     ![0,5,-1,-18,-13,3,-3,13,18,1,-5],
     ![0,-5,1,18,13,-3,3,-13,-18,-1,5],
     ![0,-1,-13,-14,-15,-16,16,15,14,13,1],
     ![0,-18,-14,1,16,-2,2,-16,-1,14,18],
     ![0,-2,-15,16,14,1,-1,-14,-16,15,2],
     ![0,2,15,-16,-14,-1,1,14,16,-15,-2],
     ![0,18,14,-1,-16,2,-2,16,1,-14,-18]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 42: ordered column 71, short triple 0, long set 27. -/
theorem accept042 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 42) (B 42)).det = 0 := by
  have hr : A 42 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 42 = ![1,2,9,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel042 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel042 0) = 65 := by decide
    rw [hw]
    decide

private def kernel043 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-4,-8,-1,-16,13,-13,16,1,8,4],
     ![0,2,4,6,-3,10,-10,3,-6,-4,-2],
     ![0,-2,-4,-6,3,-10,10,-3,6,4,2],
     ![0,4,8,1,16,-13,13,-16,-1,-8,-4],
     ![0,-5,-10,-4,-9,-3,3,9,4,10,5],
     ![0,8,5,13,10,-4,4,-10,-13,-5,-8],
     ![0,-8,-5,-13,-10,4,-4,10,13,5,8],
     ![0,5,10,4,9,3,-3,-9,-4,-10,-5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 43: ordered column 71, short triple 0, long set 47. -/
theorem accept043 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 43) (B 43)).det = 0 := by
  have hr : A 43 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 43 = ![1,2,9,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel043 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel043 0) = 43 := by decide
    rw [hw]
    decide

private def kernel044 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,6,-10,7,2,-14,14,-2,-7,10,-6],
     ![0,-3,-6,13,-1,-15,15,1,-13,6,3],
     ![0,3,6,-13,1,15,-15,-1,13,-6,-3],
     ![0,-6,10,-7,-2,14,-14,2,7,-10,6],
     ![0,2,-7,-5,8,10,-10,-8,5,7,-2],
     ![0,-1,-2,-3,7,6,-6,-7,3,2,1],
     ![0,1,2,3,-7,-6,6,7,-3,-2,-1],
     ![0,-2,7,5,-8,-10,10,8,-5,-7,2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 44: ordered column 71, short triple 0, long set 60. -/
theorem accept044 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 44) (B 44)).det = 0 := by
  have hr : A 44 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 44 = ![1,2,9,10,2,4,7,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel044 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel044 0) = 63 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
