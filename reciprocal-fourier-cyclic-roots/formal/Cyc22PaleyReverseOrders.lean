module

public import Cyc22PaleyReversePhysical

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

theorem cube_degree (s x y z : F) :
    (cubePatch phasePower s x y z).natDegree ≤ 10 := by
  have ht (a : F) : (phasePower a).natDegree ≤ 10 := by
    rw [phasePower,Polynomial.natDegree_X_pow]
    have h : a.val < 11 := ZMod.val_lt _
    omega
  have hd (a b : F) : (phasePower a - phasePower b).natDegree ≤ 10 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (ht a) (ht b))
  have he (a b c d : F) :
      (phasePower a - phasePower b - (phasePower c - phasePower d)).natDegree ≤ 10 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (hd _ _) (hd _ _))
  unfold cubePatch
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (he _ _ _ _) (he _ _ _ _))

theorem alt_degree (s x y z a b c : F) :
    (altPatch phasePower s x y z a b c).natDegree ≤ 10 := by
  have hd (u v w l m n : F) :
      (cubePatch phasePower s u v w - cubePatch phasePower s l m n).natDegree ≤ 10 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (cube_degree _ _ _ _) (cube_degree _ _ _ _))
  unfold altPatch
  apply (Polynomial.natDegree_add_le _ _).trans
  exact max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le (hd _ _ _ _ _ _) (hd _ _ _ _ _ _))) (hd _ _ _ _ _ _)

/-- Vanishing signed sums of alternating differences for every power. -/
abbrev ReverseOrders (X Y D : Keys) (h k r t a b c : F) : Prop :=
  ∀ d ∈ D, ∀ n : ℕ, signSum X Y
    (fun i => altPatch (fun x => x^n) ((d-t)*i) (k-h) (r-h) (i-h) a b c) = 0

theorem reverse_orders {q : C22ProjectiveRoot} {X Y D : Keys} {h k r t a b c : F}
    (he : ReverseEquations q X Y D h k r t a b c) : ReverseOrders X Y D h k r t a b c := by
  intro d hd n
  have hz : signSum X Y
      (fun i => altPatch phasePower ((d-t)*i) (k-h) (r-h) (i-h) a b c) = 0 := by
    apply zero_of_two_values (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
      (signed_degree X Y (fun i => alt_degree _ _ _ _ _ _ _))
    · simpa only [signSum,altPatch,cubePatch,phasePower,map_sub,map_add,map_sum,
        map_pow,atValue_X,capWave] using he d hd
    · simp [signSum,altPatch,cubePatch,phasePower,atValue_X]
  have hf := congrArg (momentMap n) hz
  simpa only [signSum,altPatch,cubePatch,phasePower,map_sub,map_add,map_sum,map_zero,
    moment_monomial] using hf

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
