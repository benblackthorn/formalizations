module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel070 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-13,-26,-28,-19,-10,10,19,28,26,13],
     ![0,-10,-31,-30,-18,-17,17,18,30,31,10],
     ![0,10,31,30,18,17,-17,-18,-30,-31,-10],
     ![0,13,26,28,19,10,-10,-19,-28,-26,-13],
     ![0,-28,-12,-40,-24,3,-3,24,40,12,28],
     ![0,-1,-24,-14,-4,-16,16,4,14,24,1],
     ![0,1,24,14,4,16,-16,-4,-14,-24,-1],
     ![0,28,12,40,24,-3,3,-24,-40,-12,-28]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 70: ordered column 74, short triple 0, long set 156. -/
theorem accept070 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 70) (B 70)).det = 0 := by
  have hr : A 70 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 70 = ![1,2,9,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel070 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel070 0) = 58 := by decide
    rw [hw]
    decide

private def kernel071 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,27,43,-18,31,58,-58,-31,18,-43,-27],
     ![0,36,50,42,45,26,-26,-45,-42,-50,-36],
     ![0,-36,-50,-42,-45,-26,26,45,42,50,36],
     ![0,-27,-43,18,-31,-58,58,31,-18,43,27],
     ![0,-18,74,67,16,9,-9,-16,-67,-74,18],
     ![0,-3,38,2,10,29,-29,-10,-2,-38,3],
     ![0,3,-38,-2,-10,-29,29,10,2,38,-3],
     ![0,18,-74,-67,-16,-9,9,16,67,74,-18]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 71: ordered column 74, short triple 0, long set 175. -/
theorem accept071 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 71) (B 71)).det = 0 := by
  have hr : A 71 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 71 = ![1,2,9,10,3,4,7,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel071 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel071 0) = 57 := by decide
    rw [hw]
    decide

private def kernel072 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,7,3,-1,6,13,-13,-6,1,-3,-7],
     ![0,24,-7,-27,8,21,-21,-8,27,7,-24],
     ![0,-24,7,27,-8,-21,21,8,-27,-7,24],
     ![0,-7,-3,1,-6,-13,13,6,-1,3,7],
     ![0,3,6,-13,1,4,-4,-1,13,-6,-3],
     ![0,7,3,-1,6,13,-13,-6,1,-3,-7],
     ![0,-7,-3,1,-6,-13,13,6,-1,3,7],
     ![0,-3,-6,13,-1,-4,4,1,-13,6,3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 72: ordered column 75, short triple 0, long set 27. -/
theorem accept072 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 72) (B 72)).det = 0 := by
  have hr : A 72 = ![0,1,2,9,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 72 = ![1,2,9,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel072 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel072 0) = 16 := by decide
    rw [hw]
    decide

private def kernel073 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-6,-1,-7,-2,3,-3,2,7,1,6],
     ![0,3,6,-2,1,4,-4,-1,2,-6,-3],
     ![0,-3,-6,2,-1,-4,4,1,-2,6,3],
     ![0,6,1,7,2,-3,3,-2,-7,-1,-6],
     ![0,10,-2,-3,-4,-5,5,4,3,2,-10],
     ![0,5,-1,4,9,3,-3,-9,-4,1,-5],
     ![0,-5,1,-4,-9,-3,3,9,4,-1,5],
     ![0,-10,2,3,4,5,-5,-4,-3,-2,10]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 73: ordered column 75, short triple 0, long set 47. -/
theorem accept073 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 73) (B 73)).det = 0 := by
  have hr : A 73 = ![0,1,3,8,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 73 = ![1,2,9,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel073 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel073 0) = 40 := by decide
    rw [hw]
    decide

private def kernel074 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,9,-4,-6,-8,-10,10,8,6,4,-9],
     ![0,1,-9,3,15,5,-5,-15,-3,9,-1],
     ![0,-1,9,-3,-15,-5,5,15,3,-9,1],
     ![0,-9,4,6,8,10,-10,-8,-6,-4,9],
     ![0,7,3,10,-16,2,-2,16,-10,-3,-7],
     ![0,-13,-4,-6,3,-10,10,-3,6,4,13],
     ![0,13,4,6,-3,10,-10,3,-6,-4,-13],
     ![0,-7,-3,-10,16,-2,2,-16,10,3,7]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 74: ordered column 75, short triple 0, long set 60. -/
theorem accept074 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 74) (B 74)).det = 0 := by
  have hr : A 74 = ![0,1,4,7,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 74 = ![1,2,9,10,3,5,6,8] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel074 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel074 0) = 26 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
