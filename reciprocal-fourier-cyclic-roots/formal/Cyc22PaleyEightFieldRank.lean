module

public import Cyc22PaleyEightFieldParent
public import Cyc22SquareLossBudget
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace EightField

variable {q : C22ProjectiveRoot} {U V W : Shore}

theorem nine_rank (h : (U,V) ∈ positiveSites q 8 9) :
    (c22OrderedFourierMinor q U V).rank = 7 := by
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp h
  obtain ⟨hu,hv⟩ : U.card = 8 ∧ V.card = 9 := mem_shape.mp hs
  have ha := loss_budget (q := q) (U := U) (V := V) (by omega) hf hl
  have he : loss q (sites (U,V)) = 1 := by omega
  rw [loss_sites,hu] at he
  change (8 : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) = 1 at he
  omega

/-- Both parent bounds have two units of spare width after deletion.
Do not assume arbitrary column deletion preserves fitting. -/
theorem deletion_gates (hw : (U,W) ∈ positiveSites q 8 10) (hs : V ⊆ W) :
    majority U + doubles V ≤ 7 ∧ doubles U + majority V ≤ 7 := by
  obtain ⟨hu,hv,hf,hr⟩ := (eight_membership q U W).mp (eight_sites q ▸ hw)
  have hl := (Finset.mem_filter.mp hw).2.2
  obtain ⟨_,h₁,h₂⟩ := positive_bounds (q := q) (U := U) (V := W) (by omega) hf hl
  have hj := (doubles_bounds hs).1
  have hk := (majority_bounds hs).1
  omega

theorem deleted_sub (q : C22ProjectiveRoot) : deleted ⊆ positiveSites q 8 9 := by
  rintro ⟨U,V⟩ h
  obtain ⟨hv,W,hs,hp⟩ := (deleted_iff q).mp h
  have hu : U.card = 8 := (mem_shape.mp (Finset.mem_filter.mp hp).1).1
  have hl := (Finset.mem_filter.mp hp).2.2
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,?_,
    extend_positive q (Finset.Subset.refl U) hs hl⟩
  obtain ⟨ht,hk⟩ := deletion_gates hp hs
  change majority U + doubles V ≤ V.card ∧ doubles U + majority V ≤ V.card
  omega

end EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
