module

public import Cyc22SquareCores
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Erase

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Every relevant single deletion has at most one dependency.
For a square of loss at most one this follows from monotonicity. -/
@[expose] def Caps (q : C22ProjectiveRoot) (E R : Labels) : Prop :=
  ∀ i ∈ R, loss q (E.erase i) ≤ 1

theorem caps_of_one {q : C22ProjectiveRoot} {E : Labels} (R : Labels)
    (h : loss q E ≤ 1) : Caps q E R :=
  fun _ _ => (loss_mono q (Finset.erase_subset _ _)).trans h

private theorem support_unique {q : C22ProjectiveRoot} {E R : Labels} {p B : Masks}
    (hp : loss q (sites p) = 1) (hB : B ∈ supports q E R) (h : Below B p) :
    sites B = core q (sites p) := by
  obtain ⟨i,_,h₁,h₂⟩ := mem_supports.mp hB
  have hs := sites_subset.mpr h
  rw [← h₂] at hs ⊢
  have hl : 0 < loss q (core q (E.erase i)) := by rw [core_one h₁]; decide
  have hsub : core q (sites p) ⊆ core q (E.erase i) := core_le_positive hs hl
  have hcore : 0 < loss q (core q (sites p)) := by rw [core_one hp]; decide
  exact Finset.Subset.antisymm
    (core_le_positive (hsub.trans (core_subset q _)) hcore) hsub

/-- One lost coordinate in an allowed profile is enough to apply the
cap. Other sites need not have been tested or deleted. -/
theorem contact {q : C22ProjectiveRoot} {E R : Labels} {p : Masks}
    (hc : Caps q E R) (hs : sites p ⊆ E)
    (hd : ∃ i ∈ R, i ∉ sites p) :
    (∑ B ∈ supports q E R, if Below B p then (1 : ℤ) else 0) =
      loss q (sites p) := by
  obtain ⟨i,hi,hn⟩ := hd
  have he : sites p ⊆ E.erase i := Finset.subset_erase.mpr ⟨hs,hn⟩
  have hle := (loss_mono q he).trans (hc i hi)
  have hnon := loss_nonneg q (sites p)
  rw [Finset.sum_boole]
  by_cases h : 0 < loss q (sites p)
  · have h₁ : loss q (E.erase i) = 1 := by
      have hk := loss_mono q he
      have hu := hc i hi
      omega
    have hchild : loss q (sites p) = 1 := by omega
    have hcard : ((supports q E R).filter (fun B => Below B p)).card = 1 := by
      refine Finset.card_eq_one_iff_existsUnique.mpr ?_
      let B := c22LabelResidualMaskEquiv (core q (E.erase i))
      have hB : B ∈ supports q E R :=
        mem_supports.mpr ⟨i,hi,h₁,(sites_mask _).symm⟩
      have hb : Below B p := by
        apply sites_subset.mp
        rw [show sites B = core q (E.erase i) from sites_mask _]
        exact core_le_positive he h
      refine ⟨B,Finset.mem_filter.mpr ⟨hB,hb⟩,?_⟩
      intro A hA
      obtain ⟨ha,hap⟩ := Finset.mem_filter.mp hA
      exact sites_injective ((support_unique hchild ha hap).trans
        (support_unique hchild hB hb).symm)
    rw [hcard]
    omega
  · have hcard : ((supports q E R).filter (fun B => Below B p)).card = 0 := by
      refine Finset.card_filter_eq_zero_iff.mpr ?_
      intro B hB hb
      obtain ⟨j,_,h₁,h₂⟩ := mem_supports.mp hB
      have hsub := sites_subset.mpr hb
      rw [← h₂] at hsub
      have hk := loss_mono q hsub
      rw [core_one h₁] at hk
      omega
    rw [hcard]
    omega

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
