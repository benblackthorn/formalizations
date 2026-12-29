module

public import Cyc22CapCentres

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

attribute [local instance] primeFact

/-- Only the two parity sizes per shore and the absence of column
doubles are used; row overlap need not be assumed. -/
theorem nine_ten_rank (q : C22ProjectiveRoot) (U V : Shore) (hm : U.card = 9)
    (ha : majority U = 7) (hd : majority V = 5)
    (he : bandMinority V = 5) (hr : doubles V = 0) :
    8 ≤ (c22OrderedFourierMinor q U V).rank := by
  by_contra hn
  have hk := lt_of_not_ge hn
  obtain ⟨h,b⟩ := one_hole hd he hr
  have ht := key_total U
  have hu := key_majority U
  by_cases h₀ : (keys U 0).card = 7
  · have h₁ : (keys U 1).card = 2 := by omega
    exact two_centre_exclusion b h₀ h₁ (centre_channels h₀ (.inl ⟨rfl,rfl⟩) hk)
  · have h₁ : (keys U 1).card = 7 := by omega
    have h₂ : (keys U 0).card = 2 := by omega
    exact two_centre_exclusion b h₁ h₂ (centre_channels h₁ (.inr ⟨rfl,rfl⟩) hk)

theorem nine_ten_cap (q : C22ProjectiveRoot) : NineTenCap q :=
  fun U V hm _ ha _ hd he hr _ => nine_ten_rank q U V hm ha hd he hr

/-- The cap applies to the original ordered labels on all 61 shapes,
not just those on which the cardinality is expected to be positive. -/
theorem simple_cap (q : C22ProjectiveRoot) {m n : ℕ} (hs : SimpleShape m n)
    {p : Masks} (hp : p ∈ shape m n) (hf : Fits p) :
    loss q (sites p) ≤ 1 :=
  cap_of_nine_ten (nine_ten_cap q) hs hp hf

/-- No cap input. The central record, the eleven remaining filter
cardinalities and the five weighted band totals are still required. -/
theorem euler_of_eleven {q : C22ProjectiveRoot} (g : CentralMirror q)
    (h : ElevenCounts q) (f : FiveBands) :
    -(c22PhysicalProjectiveDecone q).projectiveRankEuler = (495308262856 : ℤ) :=
  euler_reduced g (nine_ten_cap q) h f

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
