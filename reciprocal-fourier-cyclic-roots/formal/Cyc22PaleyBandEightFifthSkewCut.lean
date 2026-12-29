module

import Cyc22IntegralDual
public import Cyc22PaleyBandEightFifthSkew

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

open BandSeven.Parity

variable {q : C22ProjectiveRoot} {K H N : Keys}

theorem at_origin {h n : Three} (s : Sides K h.sites n.sites)
    (g : Circuit q K h.sites n.sites) (hs : h.total = 0) (hz : (∑ k ∈ K, k) = 0) :
    ∃ x d : F, x ≠ 0 ∧ d ≠ 0 ∧ K = paired x ∧ h.sites = hollow d ∧ n.sites = ink d := by
  obtain ⟨p,rfl⟩ := panel_of_card s.four
  have hp : p.total = 0 := (p.sum (fun k => k)).symm.trans hz
  obtain ⟨u⟩ := integral_dual p.points
  obtain ⟨b,v,P⟩ := recover_inlet p.card s.three g u
  obtain ⟨h₀,r,hr,hc,he⟩ := center_numerics P hs s.apart hp s.nz
  obtain ⟨t,ht,ha,hb⟩ := Three.scale hs h₀
  obtain ⟨h₉,hn⟩ := unscale hr ht ha hb he
  rw [h₉] at hc
  obtain ⟨x,hx,hk⟩ := ratio_nine s.nz hp hc
  have hu := same_holes hs ht ha hb (zeroth P hs) hn
  obtain ⟨d,hd,hh,hv⟩ := recover_shape hs ht ha hb hu
  exact ⟨x,d,hx,hd,hk,hh,hv⟩

theorem skew_necessary (s : Sides K H N) (g : Circuit q K H N) (hz : (∑ k ∈ K, k) = 0) :
    ∃ z x d : F, x ≠ 0 ∧ d ≠ 0 ∧ K = paired x ∧ H = move z (hollow d) ∧
      N = move z (ink d) := by
  obtain ⟨z,h,n,hs,rfl,rfl,hS,hg⟩ := normalize s g
  obtain ⟨x,d,hx,hd,hk,hh,hn⟩ := at_origin hS hg hs hz
  exact ⟨z,x,d,hx,hd,hk,congrArg (move z) hh,congrArg (move z) hn⟩

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
