module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel125 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,-2,-14,-4,-5,5,4,14,2,1],
     ![0,15,8,1,-6,-2,2,6,-1,-8,-15],
     ![0,-15,-8,-1,6,2,-2,-6,1,8,15],
     ![0,1,2,14,4,5,-5,-4,-14,-2,-1],
     ![0,3,-5,-2,12,-7,7,-12,2,5,-3],
     ![0,-2,-15,5,14,-10,10,-14,-5,15,2],
     ![0,2,15,-5,-14,10,-10,14,5,-15,-2],
     ![0,-3,5,2,-12,7,-7,12,-2,-5,3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 125: ordered column 89, short triple 0, long set 67. -/
theorem accept125 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 125) (B 125)).det = 0 := by
  have hr : A 125 = ![0,1,5,6,10,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 125 = ![1,3,8,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel125 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel125 0) = 7 := by decide
    rw [hw]
    decide

private def kernel126 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-4,36,10,28,-20,20,-28,-10,-36,4],
     ![0,5,-1,4,-13,25,-25,13,-4,1,-5],
     ![0,-5,1,-4,13,-25,25,-13,4,-1,5],
     ![0,4,-36,-10,-28,20,-20,28,10,36,-4],
     ![0,12,-20,-30,4,-6,6,-4,30,20,-12],
     ![0,25,17,20,23,15,-15,-23,-20,-17,-25],
     ![0,-25,-17,-20,-23,-15,15,23,20,17,25],
     ![0,-12,20,30,-4,6,-6,4,-30,-20,12]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 126: ordered column 89, short triple 0, long set 102. -/
theorem accept126 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 126) (B 126)).det = 0 := by
  have hr : A 126 = ![0,2,3,8,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 126 = ![1,3,8,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel126 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel126 0) = 53 := by decide
    rw [hw]
    decide

private def kernel127 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,30,-6,-20,-12,40,-40,12,20,6,-30],
     ![0,34,2,25,15,5,-5,-15,-25,-2,-34],
     ![0,-34,-2,-25,-15,-5,5,15,25,2,34],
     ![0,-30,6,20,12,-40,40,-12,-20,-6,30],
     ![0,-2,40,-6,14,-10,10,-14,6,-40,2],
     ![0,-28,32,15,-13,3,-3,13,-15,-32,28],
     ![0,28,-32,-15,13,-3,3,-13,15,32,-28],
     ![0,2,-40,6,-14,10,-10,14,-6,40,-2]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 127: ordered column 89, short triple 0, long set 115. -/
theorem accept127 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 127) (B 127)).det = 0 := by
  have hr : A 127 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 127 = ![1,3,8,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel127 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel127 0) = 3 := by decide
    rw [hw]
    decide

private def kernel128 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,10,20,-14,-4,28,-28,4,14,-20,-10],
     ![0,4,-3,-21,-17,20,-20,17,21,3,-4],
     ![0,-4,3,21,17,-20,20,-17,-21,-3,4],
     ![0,-10,-20,14,4,-28,28,-4,-14,20,10],
     ![0,14,-16,-24,12,-18,18,-12,24,16,-14],
     ![0,-24,7,5,3,12,-12,-3,-5,-7,24],
     ![0,24,-7,-5,-3,-12,12,3,5,7,-24],
     ![0,-14,16,24,-12,18,-18,12,-24,-16,14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 128: ordered column 89, short triple 0, long set 122. -/
theorem accept128 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 128) (B 128)).det = 0 := by
  have hr : A 128 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 128 = ![1,3,8,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel128 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel128 0) = 10 := by decide
    rw [hw]
    decide

private def kernel129 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-6,10,48,-2,-30,30,2,-48,-10,6],
     ![0,-20,26,17,-3,-1,1,3,-17,-26,20],
     ![0,20,-26,-17,3,1,-1,-3,17,26,-20],
     ![0,6,-10,-48,2,30,-30,-2,48,10,-6],
     ![0,40,14,-12,28,24,-24,-28,12,-14,-40],
     ![0,10,-2,-3,7,-5,5,-7,3,2,-10],
     ![0,-10,2,3,-7,5,-5,7,-3,-2,10],
     ![0,-40,-14,12,-28,-24,24,28,-12,14,40]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 129: ordered column 89, short triple 0, long set 149. -/
theorem accept129 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 129) (B 129)).det = 0 := by
  have hr : A 129 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 129 = ![1,3,8,10,2,3,8,9] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel129 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel129 0) = 37 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
