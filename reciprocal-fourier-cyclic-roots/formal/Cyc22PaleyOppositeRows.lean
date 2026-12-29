module

public import Cyc22PaleyOppositeSeed
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Abel

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem opposite_pulses : Within {0,1} oppositeB := by
  intro i hi
  by_contra hn
  have h₀ : i ≠ 0 := fun e => hn (Finset.mem_insert.mpr (.inl e))
  have h₁ : i ≠ 1 := fun e => hn (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr e)))
  exact hi (by simp [oppositeB,unitPulse,h₀,h₁])

theorem opposite_nonzero : oppositeB ≠ 0 := by
  intro he
  have h := congrFun he 0
  simp [oppositeB,unitPulse] at h

theorem opposite_channels (q : C22ProjectiveRoot) :
    ChannelsAt q (keys oppositeU 0) (keys oppositeU 1) (keys tenV 0) (keys tenV 1)
      (oppositeA q) oppositeB := by
  have h := paley_channels q 0 0 false false (Finset.Subset.refl _)
  have k := paley_channels q 0 1 false true (Finset.Subset.refl _)
  rw [paley_opposite_keys.1,paley_opposite_keys.2.1,
    show tenV = colCode (0,false) by decide,colCode,pack_even,pack_odd]
  refine ⟨opposite_support q,opposite_pulses,?_,?_,fun e => opposite_nonzero e.2⟩
  · intro r hr
    rw [oppositeA,oppositeB,add_add_add_comm,ft_add,Pi.add_apply,
      h.plus r hr,k.plus r hr,add_zero]
  · intro r hr
    have hs (A B C D : Signal) : (A+B)-(C+D) = (A-C)+(B-D) := by abel
    rw [oppositeA,oppositeB,hs,ft_add,Pi.add_apply,h.minus r hr,k.minus r hr,add_zero]

theorem opposite_positive (q : C22ProjectiveRoot) :
    (oppositeU,tenV) ∈ positiveSites q 8 10 :=
  Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨by decide,by decide⟩,by decide,
    positive_of_channels (opposite_channels q)⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
