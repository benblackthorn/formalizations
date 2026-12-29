module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Algebra.Module.NatInt

public section

/- An unnormalised Reynolds sum.  No group structure, measure or
   assumed value of the projection rank occurs in this lemma. -/
namespace Butson.DirectionLaw.Exceptional.PowerTrace

variable {X V : Type} [Fintype X] [AddCommGroup V] [Module ℂ V]

theorem eval_sum (A : X → V →ₗ[ℂ] V) (v : V) :
    (∑ x, A x) v = ∑ x, A x v := by
  let point : (V →ₗ[ℂ] V) →+ V :=
    { toFun := fun f => f v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum point A Finset.univ

theorem trace_restrict [FiniteDimensional ℂ V] (U : Submodule ℂ V)
    (A : X → V →ₗ[ℂ] V)
    (lands : ∀ v, (∑ x, A x) v ∈ U)
    (fixes : ∀ v : U, ∀ x, A x v.val = v.val) :
    (∑ x, LinearMap.trace ℂ V (A x)) =
      (Fintype.card X : ℂ) * (Module.finrank ℂ U : ℂ) := by
  let S : V →ₗ[ℂ] V := ∑ x, A x
  let B : V →ₗ[ℂ] U :=
    { toFun := fun v => ⟨S v, lands v⟩
      map_add' := fun v w => Subtype.ext (map_add S v w)
      map_smul' := fun c v => Subtype.ext (map_smul S c v) }
  have left : U.subtype.comp B = S := by
    apply LinearMap.ext
    intro v
    rfl
  have right : B.comp U.subtype = (Fintype.card X : ℂ) •
      (LinearMap.id : U →ₗ[ℂ] U) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (∑ x, A x) v.val = (Fintype.card X : ℂ) • v.val
    rw [eval_sum]
    simp only [fixes v, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have equality := LinearMap.trace_comp_comm' B U.subtype
  rw [left, right, map_smul, LinearMap.trace_id, smul_eq_mul] at equality
  exact (map_sum (LinearMap.trace ℂ V) A Finset.univ).symm.trans equality

end Butson.DirectionLaw.Exceptional.PowerTrace
