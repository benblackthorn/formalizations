module

public import Mathlib.RingTheory.Localization.AtPrime.Basic

import Cyc22L198LocalNakayama
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.Finiteness.Ideal

public section

namespace RF.CyclicRootRoles.At22.Nearby

/-- Generation modulo the square of the point ideal determines the entire
relocalized ideal. The finiteness witness is for the actual point ideal. -/
theorem local_rows_eq_maximal {B : Type*} [CommRing B] {p K : Ideal B} [p.IsPrime]
    (hp : p.FG) (hK : K ≤ p) (hspan : p ≤ K ⊔ p ^ 2) :
    K.map (algebraMap B (Localization.AtPrime p)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  let S := Localization.AtPrime p
  let a := algebraMap B S
  let m := IsLocalRing.maximalIdeal S
  have hm : p.map a = m := Localization.AtPrime.map_eq_maximalIdeal
  have hfg : m.FG := hm ▸ Ideal.FG.map hp a
  have hle : K.map a ≤ m := by
    rw [← hm]
    exact Ideal.map_mono hK
  have hcot : m ≤ K.map a ⊔ m ^ 2 := by
    have h : p.map a ≤ (K ⊔ p ^ 2).map a := Ideal.map_mono hspan
    simpa only [Ideal.map_sup, Ideal.map_pow, hm] using h
  exact LocalAlgebra.maximal_ideal_eq_of_le_cotangent hfg hle hcot

/-- The exact polynomial local quotient is the scalar field once the
localized row ideal is the maximal ideal of the evaluation point. -/
noncomputable def localQuotientEquivEvaluation {k B : Type*}
    [Field k] [CommRing B] [Algebra k B] (ev : B →ₐ[k] k)
    {p : Ideal B} [p.IsPrime] (hker : p = RingHom.ker ev.toRingHom)
    {K : Ideal (Localization.AtPrime p)}
    (hK : K = IsLocalRing.maximalIdeal (Localization.AtPrime p)) :
    (Localization.AtPrime p ⧸ K) ≃ₐ[k] k := by
  let S := Localization.AtPrime p
  have hs : Function.Surjective ev := by
    intro x
    exact ⟨algebraMap k B x, by simp⟩
  letI : p.IsMaximal := by
    rw [hker]
    exact RingHom.ker_isMaximal_of_surjective ev.toRingHom hs
  letI : IsScalarTower k B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let E := IsLocalization.AtPrime.equivQuotMaximalIdeal p S
  exact (Ideal.quotientEquivAlgOfEq k hK).trans <|
    (E.symm.restrictScalars k).trans <|
      (Ideal.quotientEquivAlgOfEq k hker).trans <|
        Ideal.quotientKerAlgEquivOfSurjective (f := ev) hs

end RF.CyclicRootRoles.At22.Nearby
