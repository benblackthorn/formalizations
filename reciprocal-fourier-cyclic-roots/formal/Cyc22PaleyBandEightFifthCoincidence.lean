module

public import Cyc22PaleyBandEightFifthDiscriminant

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

variable {h n : Three} {t r : F}

theorem unscale (hr : Ratio r) (ht : t ≠ 0)
    (ha : h.second = t^2) (hb : h.product = 2*t^3)
    (he : (1-r)*(n.total^3+h.second*n.total) = h.product) :
    r = 9 ∧ n.total = 3*t := by
  let x := n.total/t
  have hx : x*t = n.total := div_mul_cancel₀ _ ht
  rw [← hx,ha,hb] at he
  have hv : (1-r)*(x^3+x)=2 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ht)
    linear_combination he
  obtain ⟨hr',hx'⟩ := first_sum hr hv
  exact ⟨hr',by rw [← hx,hx']⟩

theorem center_value (hs : n.total = 3*t) : n.mean=t := by
  rw [Three.mean,hs]
  have char11 : (11 : F) = 0 := by decide
  linear_combination t*char11

theorem displaced (ha : h.second = t^2) (hb : h.product = 2*t^3)
    (h₀ : flux h n 0 = 0) (hs : n.total = 3*t) :
    n.center.product = 2*t*n.center.second := by
  have he := pulse_sum h₀
  rw [ha,hb,hs] at he
  simp only [Three.product,Three.second] at he
  simp only [Three.product,Three.second,Three.center,center_value hs]
  unfold Three.total at hs
  apply mul_left_cancel₀ (show (3:F) ≠ 0 by decide)
  linear_combination he + 15*t^2*hs

theorem same_coefficients (ht : t ≠ 0) (ha : h.second = t^2)
    (hb : h.product = 2*t^3) (h₀ : flux h n 0 = 0) (hs : n.total = 3*t) :
    n.center.second = h.second ∧ n.center.product = h.product := by
  have he := displaced ha hb h₀ hs
  have hn := n.center.nonzero n.centered
  have hm : n.center.product ≠ 0 := by
    rw [he]
    exact mul_ne_zero (mul_ne_zero (by decide) ht) hn
  have hu := Three.square n.centered hm
  rw [he] at hu
  have hc : n.center.second = t^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (4:F) ≠ 0 by decide) (pow_ne_zero 2 hn))
    linear_combination -hu
  exact ⟨hc.trans ha.symm,by rw [he,hc,hb]; ring⟩

theorem same_holes (hz : h.total = 0) (ht : t ≠ 0) (ha : h.second = t^2)
    (hb : h.product = 2*t^3) (h₀ : flux h n 0 = 0) (hs : n.total = 3*t) :
    n.sites = move t h.sites := by
  obtain ⟨he,hf⟩ := same_coefficients ht ha hb h₀ hs
  have hv : n.center.sites = h.sites := by
    ext x
    rw [← n.center.roots x,← h.roots x,he,hf,n.centered,hz]
  rw [n.transport,center_value hs,hv]

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
