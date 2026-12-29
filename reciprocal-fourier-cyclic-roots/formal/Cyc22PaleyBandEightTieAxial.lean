module

public import Cyc22PaleyBandEightTieRadiiInverse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

variable {K H N : Keys} {I J : Radii} {i j : Fin 5} {q : C22ProjectiveRoot}

theorem axial_avoid : Disjoint (axial i) (spread J) ↔ i ∉ J := by
  constructor
  · intro hd hi
    exact Finset.disjoint_left.mp hd (axial_mem.mpr (.inr (.inl rfl)))
      (spread_at.mpr hi)
  · intro hi
    refine Finset.disjoint_left.mpr fun t ht hs => ?_
    rcases axial_mem.mp ht with rfl|rfl|rfl
    · exact spread_live J hs
    · exact hi (spread_at.mp hs)
    · have h := spread_even J _ hs
      rw [neg_neg] at h
      exact hi (spread_at.mp h)

theorem axial_shift (z : F) (i : Fin 5) : (∑ t ∈ move z (axial i), t) = 3*z := by
  have hi : Function.Injective (fun t : F => z+t) := fun _ _ e => add_left_cancel e
  have hh : (∑ t ∈ axial i, t) = 0 := by
    rw [axial,(opposite_self (four_ray_ne i)).hole_sum,add_neg_cancel]
  rw [move,Finset.sum_image hi.injOn,Finset.sum_add_distrib,hh,add_zero,
    Finset.sum_const,axial_size,nsmul_eq_mul]; norm_num

theorem axial_read {z w : F} (he : move z (axial i) = move w (axial j)) :
    z = w ∧ i = j := by
  have ht := axial_shift z i
  rw [he,axial_shift] at ht
  have hz : z = w := mul_left_cancel₀ (show (3:F) ≠ 0 by decide) ht.symm
  subst w
  exact ⟨rfl,axial_inj (move_inj he)⟩

theorem axial_supply (q : C22ProjectiveRoot) (z : F) (hI : I.card = 2)
    (hJ : J.card = 2) (hi : i ∉ J) :
    Tableau (spread I) (move z (axial i)) (move z (spread J)) ∧
      Circuit q (spread I) (move z (axial i)) (move z (spread J)) ∧
      (∑ x ∈ spread I, x) = 0 := by
  have hc : (spread I).card = 4 := by rw [spread_card,hI]
  have d : Tableau (spread I) (axial i) (spread J) :=
    ⟨hc,spread_live _,axial_size _,by rw [spread_card,hJ],axial_avoid.mpr hi⟩
  exact ⟨moved_tableau d z,(translate_iff q z).mpr
    (even_return q (four_ray_ne i) (spread_even I) (spread_even J) hc d.nz),
    EvenKeys.sum (spread_even I)⟩

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
