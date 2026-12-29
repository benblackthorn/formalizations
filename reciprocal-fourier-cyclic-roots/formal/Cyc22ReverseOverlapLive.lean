module

public import Cyc22ReverseOverlapEntry

/-! The merged signal cannot vanish, even when its two coefficients at zero cancel. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {R S C D : Keys} {A B : Signal}

theorem Chart.merged_ne (c : Chart R S C D) (g : ChannelsAt q R S C D A B) :
    A + B ≠ 0 := by
  intro dead
  have w : Within {0} (A - B) := by
    intro x h
    have e : A x + B x = 0 := congrFun dead x
    rw [Pi.sub_apply] at h
    rw [← c.common, Finset.mem_inter]
    constructor
    · apply g.left
      intro a
      rw [a, zero_add] at e
      exact h (by rw [a, e, sub_zero])
    · apply g.right
      intro b
      rw [b, add_zero] at e
      exact h (by rw [b, e, sub_zero])
  have eq : A = B := sub_eq_zero.mp (prime_cut w g.minus
    (by rw [Finset.card_singleton, c.three]; decide))
  have zero : B = 0 := by
    funext x
    have e : A x + B x = 0 := congrFun dead x
    rw [eq, ← two_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  exact g.nontrivial ⟨eq.trans zero, zero⟩

theorem missing_rows (g : ChannelsAt q R S C D A B) : Zeros (R ∪ S)ᶜ (A + B) := by
  intro x hx
  have n := Finset.mem_compl.mp hx
  have a : A x = 0 := by
    by_contra h
    exact n (Finset.mem_union.mpr (Or.inl (g.left x h)))
  have b : B x = 0 := by
    by_contra h
    exact n (Finset.mem_union.mpr (Or.inr (g.right x h)))
  rw [Pi.add_apply, a, b, add_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
