module

public import Cyc22PaleyBandEightFifthLive
import Mathlib.Algebra.BigOperators.Ring.Finset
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

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Polynomial IntegralJet

variable {p : BandSeven.Parity.Panel} {h n : Three} {u : IntegralDual p.points}
  {b : F[X]} {v : ↥h.sites → F[X]}

theorem minus_recur (h n : Three) (r : ℕ) :
    flux h n (r+3) = n.total*flux h n (r+2) -
    n.second*flux h n (r+1) + n.product*flux h n r := by
  simp only [flux,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have he := (n.roots t).mpr ht
  rw [cubic] at he
  simp only [pow_add]
  linear_combination t^r*pulse h t*he

theorem nonzero_third (hs : h.total = 0) (hd : Disjoint h.sites n.sites)
    (h₀ : flux h n 0 = 0) (h₁ : flux h n 1 = 0) : flux h n 3 ≠ 0 := by
  have he := minus_recur h n 0
  rw [show 0+1 = 1 from rfl,h₀,h₁,mul_zero,mul_zero,sub_zero,add_zero] at he
  change flux h n 3 = n.total*flux h n 2 at he
  rw [he]
  exact mul_ne_zero (separate_mean hs hd h₀ h₁) (vandermonde hs hd h₀ h₁)

/-- μ₁=0 will serve twice: for the row quartic, and for the actual
eight-site interpolation on the columns. The latter is a separate proof. -/
theorem nonzero_grade (P : Inlet u h.sites n.sites b v) (hs : h.total = 0)
    (hd : Disjoint h.sites n.sites) (he : p.total ≠ 0) :
    flux h n 0 = 0 ∧ flux h n 1 = 0 ∧ qa p = p.total^2 ∧ qb p = -(p.total^3) := by
  have h₀ := zeroth P hs
  have h₁ := (mul_eq_zero.mp (first_order P hs)).resolve_left he
  have h₂ := (mul_eq_zero.mp (second_order P hs)).resolve_right (vandermonde hs hd h₀ h₁)
  have hg := third_order P hs
  rw [h₁,mul_zero,mul_zero,sub_zero,add_zero] at hg
  have h₃ := (mul_eq_zero.mp hg).resolve_right (nonzero_third hs hd h₀ h₁)
  rw [h2] at h₂
  rw [h3] at h₃
  exact ⟨h₀,h₁,(sub_eq_zero.mp h₂).symm,by linear_combination 2*p.total*h₂ - h₃⟩

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
