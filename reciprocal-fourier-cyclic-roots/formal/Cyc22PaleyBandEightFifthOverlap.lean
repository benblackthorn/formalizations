module

public import Cyc22PaleyBandEightFifthFourRows
import Mathlib.Algebra.BigOperators.Ring.Finset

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

variable {h n : Three}

theorem flux_relation (h n : Three) (j : ℕ) :
    flux h n (j+3) - n.total*flux h n (j+2) + n.second*flux h n (j+1) -
      n.product*flux h n j = 0 := by
  simp only [flux,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro t ht
  have he := (n.roots t).mpr ht
  unfold cubic at he
  simp only [pow_add]
  linear_combination t^j * pulse h t * he

theorem fourth_response (h₀ : flux h n 0 = 0) (h₂ : flux h n 2 = 0) :
    flux h n 4 = (n.product-n.total*n.second)*flux h n 1 := by
  have ha := flux_relation h n 0
  have hb := flux_relation h n 1
  rw [show 0+2 = 2 from rfl,h₂,h₀] at ha
  rw [show 1+1 = 2 from rfl,h₂] at hb
  linear_combination hb+n.total*ha

theorem pulse_sum (h₀ : flux h n 0 = 0) :
    3*(n.product-n.total*n.second)+(n.total^3+h.second*n.total)-3*h.product = 0 := by
  simp only [flux,n.sum,pulse,cubic] at h₀
  unfold Three.product Three.total Three.second
  simp only [Three.product,Three.second] at h₀
  linear_combination h₀

/-- With zero hole product, the same key would be both omitted and
a minus column, not merely a root passing a necessary test. -/
theorem progression_block (hs : h.total = 0) (hd : Disjoint h.sites n.sites)
    (h₀ : flux h n 0 = 0) (hb : h.product = 0)
    (ht : n.total^3+h.second*n.total = 0) : False := by
  have hx : n.total ∈ h.sites := by
    apply (h.roots _).mp
    rw [cubic,hs,hb]
    linear_combination ht
  have he := pulse_sum h₀
  rw [hb,ht] at he
  have hn : n.total ∈ n.sites := by
    apply (n.roots _).mp
    rw [cubic]
    apply mul_left_cancel₀ (show (3:F) ≠ 0 by decide)
    linear_combination -he
  exact Finset.disjoint_left.mp hd hx hn

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
