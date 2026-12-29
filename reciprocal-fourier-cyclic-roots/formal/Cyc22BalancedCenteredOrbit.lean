module

public import Cyc22BalancedTripleCubic
import Cyc22PaleyEightNoSpareThreeOrbit

/-!
# Use the centered triple orbit only after proving the center is avoided
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open SevenOne.Balanced

theorem combine (y k r a : F) (T : Finset F) :
    band y k (band r a T) = band (y+k*r) (k*a) T := by
  ext t
  rw [band_mem,band_mem]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨u,hu,rfl⟩ := band_mem.mp hx
    exact ⟨u,hu,by ring⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨r+a*u,band_mem.mpr ⟨u,hu,rfl⟩,by ring⟩

private theorem orbit_band {T : Finset F} (ht : T.card = 3) (p : Cubic T)
    (he : p.r ∉ T) : ∃ k : F, k ≠ 0 ∧ T = band p.r k tri := by
  let W := pull p.r 1 T
  have one : (1:F) ≠ 0 := one_ne_zero
  have hc : W.card = 3 := (pull_card p.r one T).trans ht
  have hn : (0:F) ∉ W := by
    intro h
    exact he (by simpa using pull_mem.mp h)
  have hs : ∑ x ∈ W, x = 0 := by
    have hh : 3*p.r = 3*p.r + ∑ x ∈ W, x := by
      calc
        _ = ∑ t ∈ T, t := p.mean.symm
        _ = ∑ t ∈ band p.r 1 W, t := by rw [restore p.r one]
        _ = ∑ x ∈ W, (p.r+1*x) := by
          rw [band, Finset.sum_image (affine_inj p.r one).injOn]
        _ = _ := by
          simp only [one_mul]
          rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat]
    exact add_left_cancel (show 3*p.r + ∑ x ∈ W, x = 3*p.r + 0 by
      rw [add_zero]
      exact hh.symm)
  obtain ⟨l,hl,hw⟩ := EightField.NoSpare.ThreeCut.triple_orbit hc hs hn
  have e : ({-1,-3,4} : Finset F) = band 0 (-3) tri := by decide
  refine ⟨l*(-3),mul_ne_zero hl (by decide),?_⟩
  calc
    _ = band p.r 1 W := (restore p.r one _).symm
    _ = _ := by rw [hw,e,combine,combine]; simp

theorem triple_unit {x : F} (hx : x ∈ tri) : x^3+x = 2 := by
  simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> decide

theorem scaled_root (r k x : F) (h : x ∈ band r k tri) :
    (x-r)^3 + k^2*(x-r) = 2*k^3 := by
  obtain ⟨u,hu,rfl⟩ := band_mem.mp h
  calc
    _ = k^3*(u^3+u) := by ring
    _ = _ := by rw [triple_unit hu,mul_comm]

theorem Cubic.noncentral {T : Finset F} (p : Cubic T) (ht : T.card = 3)
    (he : p.r ∉ T) : ∃ k : F, k ≠ 0 ∧ T = band p.r k tri ∧ p.a = k^2 := by
  obtain ⟨k,hk,hs⟩ := orbit_band ht p he
  have one (x : F) (hx : x ∈ T) : (p.a-k^2)*(x-p.r) = p.b-2*k^3 := by
    rw [← p.root x hx, ← scaled_root p.r k x (by rw [← hs]; exact hx)]
    ring
  obtain ⟨x,y,z,hset,hxy,_⟩ := three_points T ht
  have dx := one x (by rw [hset]; simp)
  have dy := one y (by rw [hset]; simp)
  refine ⟨k,hk,hs,sub_eq_zero.mp ?_⟩
  apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
  calc
    _ = (p.a-k^2)*(x-p.r) - (p.a-k^2)*(y-p.r) := by ring
    _ = _ := by rw [dx,dy,sub_self,zero_mul]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
