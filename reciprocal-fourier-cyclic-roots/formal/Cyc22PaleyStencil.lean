module

public import Cyc22PaleyColumnShadow
import Mathlib.Algebra.Polynomial.BigOperators

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (atValue atValue_X zero_of_two_values)

/-- A cyclic three-point stencil for arbitrary functions on F.
The six arguments, including repetitions, are never divided by sites. -/
@[expose] def stencil {R : Type*} [AddCommGroup R] (f : F → R) (t u v i : F) : R :=
  (f (i*t+u) - f (i*t+v)) + (f (i*u+v) - f (i*u+t)) + (f (i*v+t) - f (i*v+u))

/-- Sum over the positive set minus the sum over the negative set. -/
@[expose] def signSum {R : Type*} [AddCommGroup R] (P N : Keys) (f : F → R) : R :=
  (∑ i ∈ P, f i) - ∑ i ∈ N, f i

/-- Polynomial obtained by signing the three-point monomial expressions. -/
@[expose] def stencilPoly (P N : Keys) (t u v : F) : Polynomial ℤ :=
  signSum P N (stencil (fun a => Polynomial.X ^ a.val) t u v)

private theorem stencil_degree (t u v i : F) :
    (stencil (fun a => (Polynomial.X : Polynomial ℤ) ^ a.val) t u v i).natDegree ≤ 10 := by
  have ht (a : F) : ((Polynomial.X : Polynomial ℤ) ^ a.val).natDegree ≤ 10 := by
    rw [Polynomial.natDegree_X_pow]
    have hn : a.val < 11 := ZMod.val_lt _
    omega
  have hd (a b : F) :
      ((Polynomial.X : Polynomial ℤ)^a.val - Polynomial.X^b.val).natDegree ≤ 10 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (ht a) (ht b))
  unfold stencil
  apply (Polynomial.natDegree_add_le _ _).trans
  exact max_le ((Polynomial.natDegree_add_le _ _).trans (max_le (hd _ _) (hd _ _))) (hd _ _)

theorem stencilPoly_degree (P N : Keys) (t u v : F) :
    (stencilPoly P N t u v).natDegree ≤ 10 := by
  have hd (E : Keys) :
      (∑ i ∈ E, stencil (fun a => (Polynomial.X : Polynomial ℤ)^a.val) t u v i).natDegree ≤ 10 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => stencil_degree t u v i)
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hd P) (hd N))

theorem stencilPoly_one (P N : Keys) (t u v : F) :
    atValue (1 : ℤ) (stencilPoly P N t u v) = 0 := by
  simp [stencilPoly,signSum,stencil,atValue_X]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
