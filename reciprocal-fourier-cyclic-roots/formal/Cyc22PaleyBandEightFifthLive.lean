module

public import Cyc22PaleyBandEightFifthOrders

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

theorem pulse_live (hs : h.total = 0) (hd : Disjoint h.sites n.sites) :
    pulse h n.a ≠ 0 := by
  intro he
  exact Finset.disjoint_left.mp hd ((Three.pulse_roots hs _).mp he)
    (n.mem.mpr (.inl rfl))

theorem vandermonde (hs : h.total = 0) (hd : Disjoint h.sites n.sites)
    (h₀ : flux h n 0 = 0) (h₁ : flux h n 1 = 0) : flux h n 2 ≠ 0 := by
  intro h₂
  simp only [flux,n.sum] at h₀ h₁ h₂
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr n.ab) (sub_ne_zero.mpr n.ac))
    (pulse_live hs hd)
  linear_combination h₂ - (n.b+n.c)*h₁ + n.b*n.c*h₀

/-- If the two centroids agree, the difference of their two cubics
is linear. The first two weighted moments force that line to be zero. -/
theorem separate_mean (hs : h.total = 0) (hd : Disjoint h.sites n.sites)
    (h₀ : flux h n 0 = 0) (h₁ : flux h n 1 = 0) : n.total ≠ 0 := by
  intro hn
  have hl (x : F) (hx : x ∈ n.sites) :
      pulse h x = (h.second-n.second)*x + (n.product-h.product) := by
    have he := (n.roots _).mpr hx
    rw [hn,cubic] at he
    rw [pulse,cubic]
    linear_combination he
  have ha := hl _ (n.mem.mpr (.inl rfl))
  have hb := hl _ (n.mem.mpr (.inr (.inl rfl)))
  have hc := hl _ (n.mem.mpr (.inr (.inr rfl)))
  simp only [flux,n.sum,ha,hb,hc] at h₀ h₁
  have h₂ := n.nonzero hn
  have hh : n.a^2+n.b^2+n.c^2 = -2*n.second := by
    unfold Three.total at hn
    unfold Three.second
    linear_combination (n.a+n.b+n.c)*hn
  have he : h.second = n.second := by
    apply mul_left_cancel₀ (mul_ne_zero (show (-2:F) ≠ 0 by decide) h₂)
    unfold Three.total at hn
    linear_combination h₁ - (n.product-h.product)*hn - (h.second-n.second)*hh
  have hf : n.product = h.product := by
    rw [he] at h₀
    apply mul_left_cancel₀ (show (3:F) ≠ 0 by decide)
    linear_combination h₀
  apply pulse_live hs hd
  rw [ha,he,hf,sub_self,sub_self,zero_mul,zero_add]

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
