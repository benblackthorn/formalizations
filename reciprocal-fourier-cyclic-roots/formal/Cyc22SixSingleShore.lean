module

public import Cyc22SevenActual

/-! Undo the signed split on the two distinct rows over y. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

/-- Parity opposite to that of the marked column site. -/
@[expose] def opposite (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

theorem opposite_sum (a : Fin 2) : a.val + (opposite a).val = 1 := by
  fin_cases a <;> decide

theorem opposite_ne (a : Fin 2) : opposite a ≠ a := by
  fin_cases a <;> decide

/-- Bit indicating whether the given parity differs from the chosen one. -/
@[expose] noncomputable def colourBit (β s : Fin 2) : ℂ :=
  if s = β then 0 else 1

private theorem colour_sign (α β s : Fin 2) :
    (-1 : ℂ) ^ β.val * (-1) ^ ((opposite α).val * s.val) =
      (-1) ^ (α.val * s.val) * (1 - 2 * colourBit β s) := by
  fin_cases α <;> fin_cases β <;> fin_cases s <;> norm_num [opposite, colourBit]

/-- Coefficient on the majority row of actual residue r. -/
@[expose] noncomputable def back (q : C22ProjectiveRoot) (y z : F) (C : F → ℂ) (r : F) : ℂ :=
  (2*C r - (if r = y then 1 else 0)) * capWave q (-(r-y)*z)

/-- Common parity sign determined by the row parity and the selected site. -/
@[expose] noncomputable def common (q : C22ProjectiveRoot) (α : Fin 2) (y : F) (j : Fin 22) : ℂ :=
  (-1 : ℂ) ^ (α.val * (c22ActualSiteParity j).val) *
    capWave q (y * c22ActualSiteResidue j)

private theorem recenter (q : C22ProjectiveRoot) (r y z v : F) :
    capWave q (-(r-y)*z) * capWave q (r*v) =
      capWave q (y*v) * capWave q ((v-z)*(r-y)) := by
  rw [← capWave_add, ← capWave_add]
  congr 1
  ring

theorem majority_entry (q : C22ProjectiveRoot) (α : Fin 2) (r y z : F)
    (C : F → ℂ) (j : Fin 22) :
    back q y z C r * q.val ^ ((c22ActualSiteAtCRT α r).val * j.val) =
      common q α y j * (2 * (C r * capWave q ((c22ActualSiteResidue j - z)*(r-y))) -
        (if r = y then 1 else 0)) := by
  rw [back, original_entry, c22ActualSiteAtCRT_parity, c22ActualSiteAtCRT_residue]
  unfold common
  let h := capWave q (-(r-y)*z)
  let a := (-1 : ℂ) ^ (α.val * (c22ActualSiteParity j).val)
  let d : ℂ := if r = y then 1 else 0
  calc
    _ = a * (2*C r - d) * (h * capWave q (r*c22ActualSiteResidue j)) := by
      unfold a d h
      ring
    _ = _ := by
      unfold h a d
      rw [recenter]
      by_cases hr : r = y
      · subst r
        simp only [ite_true, sub_self, mul_zero, capWave_zero]
        ring
      rw [ite_eq_right hr]
      ring

theorem minority_entry (q : C22ProjectiveRoot) (α β : Fin 2) (y : F) (j : Fin 22) :
    (-1 : ℂ) ^ β.val * q.val ^ ((c22ActualSiteAtCRT (opposite α) y).val * j.val) =
      common q α y j * (1 - 2 * colourBit β (c22ActualSiteParity j)) := by
  rw [original_entry, c22ActualSiteAtCRT_parity, c22ActualSiteAtCRT_residue,
    ← mul_assoc, colour_sign, common]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
