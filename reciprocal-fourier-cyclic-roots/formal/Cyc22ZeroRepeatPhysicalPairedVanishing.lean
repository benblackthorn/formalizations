module

public import Cyc22ZeroRepeatPhysicalComposition
public import Cyc22ZeroRepeatIntegralMainOrder
public import Cyc22ZeroRepeatRawReduction

import Mathlib.Algebra.Polynomial.Div

public section

open Cyc22Tiny11.Picks renaming residue → physicalKey

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Polynomial

/-- The fixed E8 substitution has a literal, zero-constant-term displacement
from 1, and the displacement factors by X over the same residue field. -/
theorem expPoly8_one_displacement : ∃ U : F[X], expPoly8 1 = X*U+1 := by
  have h : X ∣ expPoly8 1 - 1 := by
    apply X_dvd_iff.mpr
    simp [expPoly8_coeff]
  obtain ⟨U,hU⟩ := h
  exact ⟨U, sub_eq_iff_eq_add.mp hU⟩

/-- The shifted and the raw substitution agree literally: both apply S to
the same integral determinant after coefficient reduction. -/
theorem taylor_reduce_displacement (P : ℤ[X]) (U : F[X])
    (hS : expPoly8 1 = X*U+1) :
    ((P.taylor 1).map (Int.castRingHom F)).comp (X*U) = (reduce11 P).comp (expPoly8 1) := by
  rw [taylor_apply, Polynomial.map_comp, Polynomial.comp_assoc]
  change (reduce11 P).comp
    ((((X : ℤ[X]) + C 1).map (Int.castRingHom F)).comp (X*U)) =
      (reduce11 P).comp (expPoly8 1)
  apply congrArg (fun A => (reduce11 P).comp A)
  simp [Polynomial.add_comp, hS]

/-- The physical three-pair expansion has zero coefficients through degree 15
whenever the same raw corrected matrix evaluates to zero at its primitive W.
In particular these are the actual normalized grades 0–4 (degrees 11–15),
not a caller-provided abstract equation or a new set of labels. -/
theorem actual_exp_pairs_low_zero
    (z : Fin 5 → Fin 11) (hz : Function.Injective z)
    (H N : Fin 3 → Fin 11) (hn : Function.Injective N) (y₁ y₂ : Fin 11)
    {W : ℂ} (hW : IsPrimitiveRoot W 11)
    (hzero : aeval W (integralCorrectedFive z H (Finset.univ.image N) y₁ y₂).det = 0)
    {d : ℕ} (hd : d < 16) :
    (expPairedMainAfter (physicalKey ∘ z) (physicalKey ∘ H) (physicalKey ∘ N)
      (physicalKey y₁) (physicalKey y₂)).coeff d = 0 := by
  let P := (integralCorrectedFive z H (Finset.univ.image N) y₁ y₂).det
  let A := expPairedMainAfter (physicalKey ∘ z) (physicalKey ∘ H) (physicalKey ∘ N)
    (physicalKey y₁) (physicalKey y₂)
  obtain ⟨R,hR⟩ := correctedFive_factor z hz H N hn y₁ y₂
  obtain ⟨U,hU⟩ := expPoly8_one_displacement
  have hlarge : X^21 ∣ (reduce11 P).comp (expPoly8 1) := by
    rw [← taylor_reduce_displacement P U hU]
    exact ZeroRepeatPhysicalComposition.translated_comp_dvd hW hR hzero U
  have hcoef : ((reduce11 P).comp (expPoly8 1)).coeff d = 0 :=
    X_pow_dvd_iff.mp hlarge d (lt_trans hd (by decide : 16 < 21))
  have hdifference : X^16 ∣ (reduce11 P).comp (expPoly8 1) - A :=
    correctedFive_reduce_comp_X16 z hz H N hn y₁ y₂
  have hc := X_pow_dvd_iff.mp hdifference d hd
  rw [coeff_sub] at hc
  exact (sub_eq_zero.mp hc).symm.trans hcoef

end RF.CyclicRootRoles.At22.ZeroRepeat
