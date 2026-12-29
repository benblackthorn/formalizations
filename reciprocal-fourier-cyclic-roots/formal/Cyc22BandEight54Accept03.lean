module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel015 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,1,-9,25,4,-6,6,-4,-25,9,-1],
     ![0,38,-12,4,20,14,-14,-20,-4,12,-38],
     ![0,-38,12,-4,-20,-14,14,20,4,-12,38],
     ![0,-1,9,-25,-4,6,-6,4,25,-9,1],
     ![0,-9,15,-5,8,-12,12,-8,5,-15,9],
     ![0,-6,32,26,-2,-8,8,2,-26,-32,6],
     ![0,6,-32,-26,2,8,-8,-2,26,32,-6],
     ![0,9,-15,5,-8,12,-12,8,-5,15,-9]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 15: ordered column 65, short triple 0, long set 115. -/
theorem accept015 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 15) (B 15)).det = 0 := by
  have hr : A 15 = ![0,2,4,7,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 15 = ![1,2,9,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel015 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel015 0) = 1 := by decide
    rw [hw]
    decide

private def kernel016 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,37,19,1,-17,-13,13,17,-1,-19,-37],
     ![0,20,-4,-6,-8,-10,10,8,6,4,-20],
     ![0,-20,4,6,8,10,-10,-8,-6,-4,20],
     ![0,-37,-19,-1,17,13,-13,-17,1,19,37],
     ![0,-3,5,-9,-1,7,-7,1,9,-5,3],
     ![0,-24,-26,16,36,12,-12,-36,-16,26,24],
     ![0,24,26,-16,-36,-12,12,36,16,-26,-24],
     ![0,3,-5,9,1,-7,7,-1,-9,5,-3]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 16: ordered column 65, short triple 0, long set 122. -/
theorem accept016 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 16) (B 16)).det = 0 := by
  have hr : A 16 = ![0,2,5,6,9,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 16 = ![1,2,9,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel016 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel016 0) = 62 := by decide
    rw [hw]
    decide

private def kernel017 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,13,4,-16,19,-1,1,-19,16,-4,-13],
     ![0,-12,-2,30,-26,-16,16,26,-30,2,12],
     ![0,12,2,-30,26,16,-16,-26,30,-2,-12],
     ![0,-13,-4,16,-19,1,-1,19,-16,4,13],
     ![0,15,-14,-10,-17,31,-31,17,10,14,-15],
     ![0,10,-2,8,-4,28,-28,4,-8,2,-10],
     ![0,-10,2,-8,4,-28,28,-4,8,-2,10],
     ![0,-15,14,10,17,-31,31,-17,-10,-14,15]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 17: ordered column 65, short triple 0, long set 149. -/
theorem accept017 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 17) (B 17)).det = 0 := by
  have hr : A 17 = ![0,3,4,7,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 17 = ![1,2,9,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel017 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel017 0) = 66 := by decide
    rw [hw]
    decide

private def kernel018 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,7,14,10,17,2,-2,-17,-10,-14,-7],
     ![0,2,-18,-16,-14,-12,12,14,16,18,-2],
     ![0,-2,18,16,14,12,-12,-14,-16,-18,2],
     ![0,-7,-14,-10,-17,-2,2,17,10,14,7],
     ![0,-19,-16,-24,-21,4,-4,21,24,16,19],
     ![0,2,4,6,8,10,-10,-8,-6,-4,-2],
     ![0,-2,-4,-6,-8,-10,10,8,6,4,2],
     ![0,19,16,24,21,-4,4,-21,-24,-16,-19]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 18: ordered column 65, short triple 0, long set 156. -/
theorem accept018 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 18) (B 18)).det = 0 := by
  have hr : A 18 = ![0,3,5,6,8,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 18 = ![1,2,9,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel018 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel018 0) = 46 := by decide
    rw [hw]
    decide

private def kernel019 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![0,-1,9,8,-4,-5,5,4,-8,-9,1],
     ![0,-16,-10,-4,-20,-14,14,20,4,10,16],
     ![0,16,10,4,20,14,-14,-20,-4,-10,-16],
     ![0,1,-9,-8,4,5,-5,-4,8,9,-1],
     ![0,-35,-15,-6,-30,-21,21,30,6,15,35],
     ![0,28,-10,-26,24,30,-30,-24,26,10,-28],
     ![0,-28,10,26,-24,-30,30,24,-26,-10,28],
     ![0,35,15,6,30,21,-21,-30,-6,-15,-35]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 19: ordered column 65, short triple 0, long set 175. -/
theorem accept019 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 19) (B 19)).det = 0 := by
  have hr : A 19 = ![0,4,5,6,7,0,1,10] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 19 = ![1,2,9,10,1,4,7,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel019 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel019 0) = 42 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
