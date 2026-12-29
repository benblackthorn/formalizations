module

public import Cyc22PrimeBalanced
public import Cyc22SquareTieLabels
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.LinearIndependent.Defs

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton
  (BelowDegree Covered interp interp_degree interp_value interp_zero pascal)

/-- A rank witness on the original two signed column words, allowing
extra columns. No condition on their overlap occurs in this receiver. -/
abbrev PascalGuard (a b : ℕ) (P N : Keys) : Prop :=
  ∀ A B : Polynomial F, BelowDegree A a → BelowDegree B b →
    (∀ i ∈ P, A.eval i + B.eval i = 0) →
    (∀ i ∈ N, A.eval i - B.eval i = 0) → A = 0 ∧ B = 0

theorem guard_pascal {β : Type} {v l : β → ℕ} {a b : ℕ} {P N : Keys}
    (ha : a ≤ 11) (hb : b ≤ 11) (hp : Covered v l P 0) (hn : Covered v l N 1)
    (hg : PascalGuard a b P N) : LinearIndependent F (pascal a b v l).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf
  let x (i : Fin a) := f (Sum.inl i)
  let y (i : Fin b) := f (Sum.inr i)
  have eqn (j : β) :
      (interp x).eval (v j : F) + (interp y).eval (v j : F) * (-1)^l j = 0 := by
    have h := congrFun hf j
    rw [Finset.sum_apply,Fintype.sum_sum_type] at h
    rw [interp_value ha,interp_value hb,Finset.sum_mul]
    change (∑ i : Fin a, x i * ((v j).choose i.val : F)) +
      (∑ i : Fin b, y i * (((v j).choose i.val : F) * (-1)^l j)) = 0 at h
    simpa only [mul_assoc] using h
  have h₁ (r : F) (hr : r ∈ P) : (interp x).eval r + (interp y).eval r = 0 := by
    obtain ⟨j,hj,ht⟩ := hp r hr
    simpa only [hj,ZMod.natCast_zmod_val,ht,pow_zero,mul_one] using eqn j
  have h₂ (r : F) (hr : r ∈ N) : (interp x).eval r - (interp y).eval r = 0 := by
    obtain ⟨j,hj,ht⟩ := hn r hr
    simpa only [hj,ZMod.natCast_zmod_val,ht,pow_one,mul_neg_one,sub_eq_add_neg] using eqn j
  obtain ⟨h₃,h₄⟩ := hg _ _ (interp_degree x) (interp_degree y) h₁ h₂
  intro i
  cases i with
  | inl i => exact congrFun (interp_zero ha h₃) i
  | inr i => exact congrFun (interp_zero hb h₄) i

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
