module

import Cyc22CenteredInversion
import Cyc22SixPowerOrient
public import Cyc22RestPush

/-! Keep row orientation, never interchange the column parities. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_add → ft_plus
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
  renaming exchange_rows → row_swap

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed

attribute [local instance] primeFact

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter.Seed
  renaming fourier_sub → ft_less

theorem push_channels {q : C22ProjectiveRoot} {k c l : F} (hl : l ≠ 0)
    {U V C D : Keys} {A B : Signal}
    (h : ChannelsAt q U V (copy k l C) (copy k l D) A B) :
    ChannelsAt q (copy c l U) (copy c l V) C D (push q k c l hl A) (push q k c l hl B) := by
  refine ⟨push_within q k c l hl h.left, push_within q k c l hl h.right, ?_, ?_, ?_⟩
  · intro t ht
    rw [ft_plus, ft_push, ft_push, ← mul_add, ← ft_plus,
      h.plus _ ((copy_mem k hl t).mpr ht), mul_zero]
  · intro t ht
    rw [ft_less, ft_push, ft_push, ← mul_sub, ← ft_less,
      h.minus _ ((copy_mem k hl t).mpr ht), mul_zero]
  · exact fun he => h.nontrivial ⟨push_zero he.1, push_zero he.2⟩

/-- Either ordering of the two row key sets by parity. -/
@[expose] def First (p : Masks) (U V : Keys) : Prop :=
  (keys p.1 0 = U ∧ keys p.1 1 = V) ∨ (keys p.1 1 = U ∧ keys p.1 0 = V)

theorem first_rows {q : C22ProjectiveRoot} {p : Masks} (h : Actual q p) :
    ∃ U V A B, First p U V ∧ U.card = 6 ∧ V.card = 3 ∧
      ChannelsAt q U V (keys p.2 0) (keys p.2 1) A B := by
  obtain ⟨A,B,hc⟩ := physical_channels h.defect
  rcases h.rows with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨_,_,A,B,Or.inl ⟨rfl,rfl⟩,h₁,h₂,hc⟩
  · exact ⟨_,_,B,A,Or.inr ⟨rfl,rfl⟩,h₁,h₂,row_swap hc⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
