module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel025 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,19,1,5,-13,13,-5,-1,-19,-4],
     ![0,-24,-4,5,3,-10,10,-3,-5,4,24],
     ![0,24,4,-5,-3,10,-10,3,5,-4,-24],
     ![0,-4,-19,-1,-5,13,-13,5,1,19,4],
     ![0,5,-1,15,-13,3,-3,13,-15,1,-5],
     ![0,10,-2,-14,-4,-5,5,4,14,2,-10],
     ![0,-10,2,14,4,5,-5,-4,-14,-2,10],
     ![0,-5,1,-15,13,-3,3,-13,15,-1,5]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 25: ordered column 67, short triple 0, long set 67. -/
theorem accept025 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 25) (B 25)).det = 0 := by
  have hr : A 25 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 25 = ![1,2,9,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel025 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel025 0) = 7 := by decide
    rw [hw]
    decide

private def kernel026 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-17,10,-18,-24,14,-14,24,18,-10,17],
     ![0,14,28,20,-10,-18,18,10,-20,-28,-14],
     ![0,-14,-28,-20,10,18,-18,-10,20,28,14],
     ![0,17,-10,18,24,-14,14,-24,-18,10,-17],
     ![0,31,18,-6,-8,-10,10,8,6,-18,-31],
     ![0,18,-8,32,6,-20,20,-6,-32,8,-18],
     ![0,-18,8,-32,-6,20,-20,6,32,-8,18],
     ![0,-31,-18,6,8,10,-10,-8,-6,18,31]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 26: ordered column 67, short triple 0, long set 102. -/
theorem accept026 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 26) (B 26)).det = 0 := by
  have hr : A 26 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 26 = ![1,2,9,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel026 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel026 0) = 16 := by decide
    rw [hw]
    decide

private def kernel027 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,12,2,14,4,5,-5,-4,-14,-2,-12],
     ![0,16,-12,4,-2,-30,30,2,-4,12,-16],
     ![0,-16,12,-4,2,30,-30,-2,4,-12,16],
     ![0,-12,-2,-14,-4,-5,5,4,14,2,12],
     ![0,4,8,-10,-6,9,-9,6,10,-8,-4],
     ![0,8,-6,24,10,-4,4,-10,-24,6,-8],
     ![0,-8,6,-24,-10,4,-4,10,24,-6,8],
     ![0,-4,-8,10,6,-9,9,-6,-10,8,4]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 27: ordered column 67, short triple 0, long set 115. -/
theorem accept027 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 27) (B 27)).det = 0 := by
  have hr : A 27 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 27 = ![1,2,9,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel027 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel027 0) = 61 := by decide
    rw [hw]
    decide

private def kernel028 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,4,-14,12,-17,20,-20,17,-12,14,-4],
     ![0,-2,18,-6,-8,12,-12,8,6,-18,2],
     ![0,2,-18,6,8,-12,12,-8,-6,18,-2],
     ![0,-4,14,-12,17,-20,20,-17,12,-14,4],
     ![0,-6,10,-18,31,-30,30,-31,18,-10,6],
     ![0,-12,-2,8,-4,28,-28,4,-8,2,12],
     ![0,12,2,-8,4,-28,28,-4,8,-2,-12],
     ![0,6,-10,18,-31,30,-30,31,-18,10,-6]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 28: ordered column 67, short triple 0, long set 122. -/
theorem accept028 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 28) (B 28)).det = 0 := by
  have hr : A 28 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 28 = ![1,2,9,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel028 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel028 0) = 47 := by decide
    rw [hw]
    decide

private def kernel029 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,2,26,-5,30,-1,1,-30,5,-26,-2],
     ![0,-12,-24,-14,-26,-16,16,26,14,24,12],
     ![0,12,24,14,26,16,-16,-26,-14,-24,-12],
     ![0,-2,-26,5,-30,1,-1,30,-5,26,2],
     ![0,-14,-28,-31,-34,7,-7,34,31,28,14],
     ![0,16,10,4,20,-8,8,-20,-4,-10,-16],
     ![0,-16,-10,-4,-20,8,-8,20,4,10,16],
     ![0,14,28,31,34,-7,7,-34,-31,-28,-14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 29: ordered column 67, short triple 0, long set 149. -/
theorem accept029 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 29) (B 29)).det = 0 := by
  have hr : A 29 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 29 = ![1,2,9,10,1,5,6,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel029 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel029 0) = 59 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
