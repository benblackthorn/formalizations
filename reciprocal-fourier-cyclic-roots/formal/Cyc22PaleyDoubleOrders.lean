module

public import Cyc22PaleyDoubleStencil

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

theorem offset_degree (t u v i x : F) :
    (stencil (fun a => phasePower (a+x)) t u v i).natDegree ≤ 10 := by
  simpa only [mixedStencil,stencil,one_mul,add_assoc] using
    mixed_degree t u v (t+x) (u+x) (v+x) i 1

theorem gap_degree (t u v c d i : F) :
    (gapStencil phasePower t u v c d i).natDegree ≤ 10 := by
  have hs : (stencil phasePower t u v i).natDegree ≤ 10 := by
    simpa only [add_zero] using offset_degree t u v i 0
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le hs (offset_degree t u v i ((i-c)*d)))

/-- All powers give vanishing signed sums of the three-point gap expression. -/
abbrev GapOrders (P N T : Keys) (c d : F) : Prop :=
  ∀ t ∈ T, ∀ u ∈ T, ∀ v ∈ T, ∀ k : ℕ,
    signSum P N (gapStencil (fun x => x^k) t u v c d) = 0

theorem gap_orders {q : C22ProjectiveRoot} {P N T : Keys} {c d : F}
    (h : GapLine q P N T c d) : GapOrders P N T c d := by
  obtain ⟨a,b,ha⟩ := h
  intro t ht u hu v hv k
  have he : signSum P N (gapStencil (capWave q) t u v c d) = 0 := by
    rw [gap_evaluation,ha t ht,ha u hu,ha v hv]
    ring
  have hz : signSum P N (gapStencil phasePower t u v c d) = 0 := by
    apply zero_of_two_values (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
      (signed_degree P N (gap_degree t u v c d))
    · simpa only [signSum,gapStencil,stencil,phasePower,map_sub,map_add,map_sum,
        map_pow,atValue_X,capWave] using he
    · simp [signSum,gapStencil,stencil,phasePower,atValue_X]
  have hf := congrArg (momentMap k) hz
  simpa only [signSum,gapStencil,stencil,phasePower,map_sub,map_add,map_sum,map_zero,
    moment_monomial] using hf

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
