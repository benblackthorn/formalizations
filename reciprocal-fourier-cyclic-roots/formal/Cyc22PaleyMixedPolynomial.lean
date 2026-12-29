module

public import Cyc22PaleyMixedStencil
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.ZMod.Basic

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

/-- Integer representatives are taken *after* forming each exponent
in F. This identity is at the actual primitive root, not a Newton lift. -/
@[expose] def phasePower (a : F) : Polynomial ℤ := Polynomial.X ^ a.val

theorem signed_degree (P N : Keys) {f : F → Polynomial ℤ}
    (hd : ∀ i, (f i).natDegree ≤ 10) : (signSum P N f).natDegree ≤ 10 := by
  have hp (Q : Keys) : (∑ i ∈ Q, f i).natDegree ≤ 10 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => hd i
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hp P) (hp N))

theorem mixed_degree (t u v r s w i j : F) :
    (mixedStencil phasePower t u v r s w i j).natDegree ≤ 10 := by
  have ht (a : F) : (phasePower a).natDegree ≤ 10 := by
    rw [phasePower,Polynomial.natDegree_X_pow]
    have h : a.val < 11 := ZMod.val_lt _
    omega
  have hd (a b : F) : (phasePower a - phasePower b).natDegree ≤ 10 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (ht a) (ht b))
  unfold mixedStencil
  apply (Polynomial.natDegree_add_le _ _).trans
  exact max_le ((Polynomial.natDegree_add_le _ _).trans (max_le (hd _ _) (hd _ _))) (hd _ _)

theorem mixed_moment (q : C22ProjectiveRoot) {P N : Keys} {t u v r s w : F}
    (he : signPair P N (mixedStencil (capWave q) t u v r s w) = 0) (k : ℕ) :
    signPair P N (mixedStencil (fun x => x^k) t u v r s w) = 0 := by
  have hz : signPair P N (mixedStencil phasePower t u v r s w) = 0 := by
    apply zero_of_two_values (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
    · exact signed_degree P N (fun i => signed_degree P N (mixed_degree t u v r s w i))
    · simpa only [signPair,signSum,mixedStencil,phasePower,map_sub,map_add,map_sum,
        map_pow,atValue_X,capWave] using he
    · simp [signPair,signSum,mixedStencil,phasePower,atValue_X]
  have h := congrArg (momentMap k) hz
  simpa only [signPair,signSum,mixedStencil,phasePower,map_sub,map_add,map_sum,
    map_zero,moment_monomial] using h

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
