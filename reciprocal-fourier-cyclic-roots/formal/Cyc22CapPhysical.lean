module

public import Cyc22CapChannels
import Cyc22PhysicalZeroExtendRows
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Rank

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

attribute [local instance] primeFact

theorem physical_channels {q : C22ProjectiveRoot} {U V : Shore}
    (hr : (c22OrderedFourierMinor q U V).rank < U.card) :
    ∃ A B, ChannelsAt q (keys U 0) (keys U 1) (keys V 0) (keys V 1) A B := by
  by_contra hn
  have hl : LinearIndependent ℂ (c22OrderedFourierMinor q U V).row := by
    apply Fintype.linearIndependent_iff.mpr
    intro x hx i
    let w := zeroFill U x
    have hs (j : Fin 22) : w j ≠ 0 → j ∈ U := by
      intro h
      by_contra hm
      exact h (dite_eq_right hm)
    let A := c22ActualCRTParityWord w 0
    let B := c22ActualCRTParityWord w 1
    have hz := zeroFill_transform q U V x hx
    have he : A = 0 ∧ B = 0 := by
      by_contra hne
      apply hn
      refine ⟨A,B,fun _ h => mem_keys.mpr (hs _ h),fun _ h => mem_keys.mpr (hs _ h),
        ?_,?_,hne⟩
      · intro r h
        exact (c22ActualPositiveTransform_crt_channels q w r).1.symm.trans (hz _ (mem_keys.mp h))
      · intro r h
        exact (c22ActualPositiveTransform_crt_channels q w r).2.symm.trans (hz _ (mem_keys.mp h))
    have hwi : w i.val = 0 := by
      have hu := site_key i.val
      rcases parity_cases (c22ActualSiteParity i.val) with h|h
      · rw [h] at hu
        exact (congrArg w hu).symm.trans (congrFun he.1 (c22ActualSiteResidue i.val))
      · rw [h] at hu
        exact (congrArg w hu).symm.trans (congrFun he.2 (c22ActualSiteResidue i.val))
    exact (show w i.val = x i from dite_eq_left i.property).symm.trans hwi
  exact (ne_of_lt hr) (hl.rank_matrix.trans (Fintype.card_coe U))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
