module

public import Cyc22PaleyPhysicalWord
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore} {A B : Signal}

private theorem physical_dependent
    (v : ChannelsAt q (keys U 0) (keys U 1) (keys V 0) (keys V 1) A B) :
    ∑ i : ↥U, physicalWord A B i.val • (c22OrderedFourierMinor q U V).row i = 0 := by
  funext j
  let g (i : Fin 22) := physicalWord A B i * q.val ^ (i.val * j.val.val)
  calc
    _ = ∑ i : ↥U, g i.val := by
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change physicalWord A B i.val * c22OrderedFourierMinor q U V i j =
        physicalWord A B i.val * q.val ^ (i.val.val * j.val.val)
      rw [c22OrderedFourierMinor_entry]
    _ = ∑ i ∈ U, g i := (Finset.sum_subtype U (fun _ => Iff.rfl) g).symm
    _ = c22ActualPositiveTransform q (physicalWord A B) j.val := by
      refine Finset.sum_subset (Finset.subset_univ U) ?_
      intro i _ hi
      have hz : physicalWord A B i = 0 := by
        by_contra hn
        exact hi (physical_support v i hn)
      simp only [g,hz,zero_mul]
    _ = _ := physical_kills v j.val j.property

theorem positive_of_channels
    (v : ChannelsAt q (keys U 0) (keys U 1) (keys V 0) (keys V 1) A B) :
    0 < loss q (sites (U,V)) := by
  rw [loss_sites]
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ)
  by_contra hn
  have hk : (c22OrderedFourierMinor q U V).rank = Fintype.card ↥U := by
    have hh := Matrix.rank_le_card_height (c22OrderedFourierMinor q U V)
    rw [Fintype.card_coe] at hh ⊢
    omega
  have hi : LinearIndependent ℂ (c22OrderedFourierMinor q U V).row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank,Matrix.finrank_span_range_row]
    exact hk.symm
  have hw : physicalWord A B = 0 := by
    funext i
    change physicalWord A B i = 0
    by_contra h
    exact h (Fintype.linearIndependent_iff.mp hi (fun u => physicalWord A B u.val)
      (physical_dependent v) ⟨i,physical_support v i h⟩)
  apply v.nontrivial
  have e := physical_even A B
  have o := physical_odd A B
  rw [hw] at e o
  exact ⟨e.symm,o.symm⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
