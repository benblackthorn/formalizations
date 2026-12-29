module

import Cyc22SixColumnHigh
public import Cyc22ReverseQuarticNonzero
public import Cyc22ReverseQuarticEliminate
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Centre both quartics and the complement by the same shift. Keep the shared zero in S. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming mod11 → eleven

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
namespace Quartic

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem sum_field : (∑ x : F, x) = 0 := by
  have h : (∑ x : F, x) = ∑ x : F, -x := by
    refine Finset.sum_bij (fun a _ => -a) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x _ y _ e
      exact (neg_neg x).symm.trans ((congrArg Neg.neg e).trans (neg_neg y))
    · intro y _
      exact ⟨-y,Finset.mem_univ _,neg_neg y⟩
    · intro x _
      exact (neg_neg x).symm
  rw [Finset.sum_neg_distrib] at h
  have h2 : 2*(∑ x : F, x) = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left ne2

variable {R S C D : Keys} {p : F}

theorem common_mean (c : Chart R S C D) (h : Forcing (R ∪ S)ᶜ (S.erase 0) D p) :
    ∃ m : F, (∑ x ∈ R.erase 0, x) = 4*m ∧ (∑ x ∈ S, x) = 4*m ∧
      (∑ x ∈ (R ∪ S)ᶜ, x) = 3*m := by
  obtain ⟨h₁,h₂,hu⟩ := row_split c
  have hs := sum_field
  rw [← hu,Finset.sum_union h₂,Finset.sum_union h₁] at hs
  have hy : (∑ x ∈ S.erase 0, x) = ∑ x ∈ S, x := by
    simpa only [zero_add] using Finset.add_sum_erase S (fun x : F => x) c.both.2
  have hh := hole_sum h c.short_only c.three (third_nonzero c h)
  rw [hy] at hh
  let m := (∑ x ∈ S, x)/4
  have hm : (∑ x ∈ S, x) = 4*m := by
    unfold m
    rw [mul_comm, div_mul_cancel₀ _ ne4]
  refine ⟨m,?_,hm,?_⟩
  · linear_combination hs - hh + hm
  · linear_combination hh - 2*hm - m*eleven

end Quartic
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end
