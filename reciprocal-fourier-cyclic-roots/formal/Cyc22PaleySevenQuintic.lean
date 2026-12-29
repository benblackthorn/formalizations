module

public import Cyc22PaleySevenStripChecks
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Finset.Range

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

variable {A : Polynomial F}

/-- Value of the residue polynomial at the specified argument. -/
@[expose] def values (P : Polynomial F) (x : F) : F := P.eval x

theorem eval_five (ha : A.natDegree < 6) (x : F) :
    A.eval x = A.coeff 5*x^5 + A.coeff 4*x^4 + A.coeff 3*x^3 +
      A.coeff 2*x^2 + A.coeff 1*x + A.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' ha]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  ring

theorem eval_two (ha : A.natDegree < 6) : A.eval 2 = (strip (values A)).two := by
  simp only [Strip.two,strip,values,eval_five ha]
  ring

theorem eval_three (ha : A.natDegree < 6) : A.eval 3 = (strip (values A)).three := by
  simp only [Strip.three,strip,values,eval_five ha]
  ring

theorem eval_ten (ha : A.natDegree < 6) : A.eval 10 = (strip (values A)).ten := by
  simp only [Strip.ten,strip,values,eval_five ha]
  ring

open Legendre.Kary.Signed.C22PrimeNewton (bounded_roots)

theorem strip_eq {P : Polynomial F} (ha : A.natDegree < 6) (hp : P.natDegree < 6)
    (he : strip (values A) = strip (values P)) : A = P := by
  have hd : (A-P).natDegree < 6 :=
    lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ha hp)
  have hc : 6 ≤ ({4,5,6,7,8,9} : Keys).card := by decide
  apply sub_eq_zero.mp
  apply bounded_roots (.inr hd) hc
  intro x hx
  rw [Polynomial.eval_sub,sub_eq_zero]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
  · exact congrArg Strip.p he
  · exact congrArg Strip.a he
  · exact congrArg Strip.b he
  · exact congrArg Strip.c he
  · exact congrArg Strip.d he
  · exact congrArg Strip.e he

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
