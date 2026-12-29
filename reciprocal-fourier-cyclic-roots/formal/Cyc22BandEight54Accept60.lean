module

public import Cyc22BandEight54Address
public import Cyc22BandEight54Cyclic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open NoHole64

noncomputable section

private def kernel300 (j : Fin 8) (t : ZMod 11) : ℤ :=
  (![![11,-14,27,-20,43,-15,4,1,-13,-5,-19],
     ![0,-3,5,-20,10,-4,4,-10,20,-5,3],
     ![-33,16,-23,4,9,14,8,13,-4,1,-5],
     ![0,1,-9,-19,15,-28,28,-15,19,9,-1],
     ![0,1,-9,-19,15,-28,28,-15,19,9,-1],
     ![33,5,-1,4,-13,-8,-14,-9,-4,23,-16],
     ![0,-3,5,-20,10,-4,4,-10,20,-5,3],
     ![-11,19,5,13,-1,-4,15,-43,20,-27,14]] : Fin 8 → Fin 11 → ℤ) j ⟨t.val,t.val_lt⟩

/-- Address 300: ordered column 57, short triple 1, long set 331. -/
theorem accept300 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 300) (B 300)).det = 0 := by
  have hr : A 300 = ![1,6,7,8,9,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 300 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel300 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel300 0) = 47 := by decide
    rw [hw]
    decide

/-- Address 301: ordered column 57, short triple 1, long set 401. -/
theorem accept301 {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 11) :
    (bank ξ (A 301) (B 301)).det = 0 := by
  have hr : A 301 = ![2,6,7,8,9,1,2,8] := by
    funext i
    fin_cases i <;> rfl
  have hc : B 301 = ![1,2,3,5,6,8,9,10] := by
    funext j
    fin_cases j <;> rfl
  rw [hr,hc]
  apply signed_certificate hξ _ _ kernel300 0
  · intro i
    fin_cases i <;> decide +kernel
  · have hw : packetRead (9 : ZMod 67) (kernel300 0) = 47 := by decide
    rw [hw]
    decide

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
