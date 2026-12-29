module

public import Cyc22PaleyBandSevenReverseCount
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

/-- All original fitting ordered square masks, including reverse order,
at unit loss. This is the existing weighted band with ties discharged. -/
theorem ordered (q : C22ProjectiveRoot) :
    bandTotal 7 = ((positiveSites q 7 7).card : ℤ) := by
  rw [← diagonal_total (ties_proved q) (by decide : 6 ≤ 7) (by decide : 7 ≤ 10),
    positiveSites,← Finset.sum_boole]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases h : Fits p ∧ 0 < loss q (sites p)
  · have hs := unit_loss (q := q) (T := p) (Finset.mem_filter.mpr ⟨hp,h⟩)
    rw [trimmed,ite_eq_left h.1,ite_eq_left h,hs]
  · rw [ite_eq_right h,trimmed]
    by_cases hf : Fits p
    · have hn : ¬ 0 < loss q (sites p) := fun hl => h ⟨hf,hl⟩
      have hz := loss_nonneg q (sites p)
      rw [ite_eq_left hf]
      omega
    · rw [ite_eq_right hf]

/-- Actual strict majority orientation. The opposite order is not
another copy within this subset, even if the two mask sizes agree. -/
@[expose] def forward (q : C22ProjectiveRoot) :=
  (positiveSites q 7 7).filter BandVisit

theorem weighted (q : C22ProjectiveRoot) :
    bandTotal 7 = 2 * ((forward q).card : ℤ) := by
  rw [← band_weighted q,forward,positiveSites,Finset.filter_filter,← Finset.sum_boole]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases h : BandVisit p
  · rw [bandLoss,ite_eq_left h]
    have hf : Fits p := by
      obtain ⟨hu,hv⟩ := mem_shape.mp hp
      obtain ⟨a,b,c⟩ := split_numbers p.1
      obtain ⟨d,e,f⟩ := split_numbers p.2
      unfold BandVisit at h
      unfold Fits
      omega
    by_cases hl : 0 < loss q (sites p)
    · have hh := And.intro hf hl
      have hs := unit_loss (q := q) (T := p) (Finset.mem_filter.mpr ⟨hp,hh⟩)
      rw [ite_eq_left (And.intro hh h),hs]
    · have hn : ¬ ((Fits p ∧ 0 < loss q (sites p)) ∧ BandVisit p) :=
        fun he => hl he.1.2
      have hz := loss_nonneg q (sites p)
      rw [ite_eq_right hn]
      omega
  · have hn : ¬ ((Fits p ∧ 0 < loss q (sites p)) ∧ BandVisit p) :=
      fun he => h he.2
    rw [bandLoss,ite_eq_right h,ite_eq_right hn]

theorem twice_forward (q : C22ProjectiveRoot) :
    (positiveSites q 7 7).card = 2 * (forward q).card := by
  have h := ordered q
  rw [weighted q] at h
  omega

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
