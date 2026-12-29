module

public import Cyc22PaleyBandEightTieOblique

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

variable {p b s a v w r f g k : F}

theorem no_seventh (d : TopFive p 0 0 a v 0 0 f g)
    (h : Residues 0 a v 0 0 f g k) (hp : p ≠ 0) : k ≠ 7*p := by
  intro hk
  have ha : 2*a = -p := by linear_combination d.six
  have hg : g = -7*p*v := by linear_combination h.square - v*hk
  have hf : f = p^2+14*v^2 := by
    apply mul_left_cancel₀ hp
    linear_combination -d.two + f*ha - 2*v*hg
  apply squares_separate hp (2*v)
  apply mul_left_cancel₀ (show (5:F) ≠ 0 by decide)
  have char11 : (11 : F) = 0 := by decide
  linear_combination 4*d.four - 8*hf - (2*a-p)*ha - 8*v^2*char11

theorem progression (d : TopFive p b s a v w r f g)
    (h : Residues s a v w r f g k) (n : NewtonZero p b s a v w r)
    (m : Mode b p w k) (hp : p ≠ 0) :
    b = 0 ∧ w = 0 ∧ s = 0 ∧ r = 0 ∧ k ≠ 7*p := by
  have hb := zero_product d h n m hp
  subst b
  have hw : w = 0 := by
    rcases m with hm|hm|⟨hm,_⟩ <;> simpa using hm
  subst w
  have hs : s = 0 := by
    by_contra hs
    have hv : v = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero (show (2:F) ≠ 0 by decide) hs)
      linear_combination d.five
    have hg : g = 0 := by linear_combination h.square - k*hv
    apply h.live
    rw [hg,hv]
    ring
  subst s
  have hr : r = 0 := by linear_combination h.cubic
  subst r
  exact ⟨rfl,rfl,rfl,rfl,no_seventh d h hp⟩

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
