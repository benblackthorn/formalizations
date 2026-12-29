module

public import Cyc22PaleyFourPatch

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (atValue_X zero_of_two_values)

theorem four_degree (l x u v a b : F) :
    (fourPatch phasePower l x u v a b).natDegree ≤ 10 := by
  unfold fourPatch
  have ha (s i j : F) : (fourMinor phasePower s i j a b +
      fourMinor phasePower 0 i j a b).natDegree ≤ 10 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (four_minor_degree _ _ _ _ _) (four_minor_degree _ _ _ _ _))
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (ha _ _ _))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (ha _ _ _))
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le (four_minor_degree _ _ _ _ _) (four_minor_degree _ _ _ _ _))

theorem four_moment {q : C22ProjectiveRoot} {l x u v a b : F}
    (h : fourPatch (capWave q) l x u v a b = 0) (n : ℕ) :
    fourPatch (fun t => t^n) l x u v a b = 0 := by
  have hz : fourPatch phasePower l x u v a b = 0 := by
    apply zero_of_two_values (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
      (four_degree _ _ _ _ _ _)
    · simpa only [fourPatch,fourMinor,fourCell,phasePower,map_sub,map_add,
        map_pow,atValue_X,capWave] using h
    · simp [fourPatch,fourMinor,fourCell,phasePower,atValue_X]
  have hf := congrArg (momentMap n) hz
  simpa only [fourPatch,fourMinor,fourCell,phasePower,map_sub,map_add,map_zero,
    moment_monomial] using hf

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
