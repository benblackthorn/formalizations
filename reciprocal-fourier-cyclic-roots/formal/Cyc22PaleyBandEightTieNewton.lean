module

public import Cyc22PaleyBandEightTieProduct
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

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open BandSeven.Parity

variable {h : Three} {n c : Panel} {s a v w r f g : F}

theorem joint_top (d : Split n c s a v w r f g) (hs : h.total = 0)
    (hd : Disjoint h.sites n.points) (hc : c.points = (h.sites ∪ n.points)ᶜ) :
    TopFive h.second h.product s a v w r f g := by
  have he := (joint_marker hd hc).symm
  rw [mul_assoc,h.polynomial hs,joint_octic d] at he
  obtain ⟨hi,hj,hl,hm,hn⟩ := upper_read he
  have hf : 2*f+a^2-2*s*r-v^2 = h.second^2 := by
    linear_combination hl - h.second*hi
  refine ⟨?_,?_,hf,?_,?_⟩
  · linear_combination hi
  · linear_combination hj
  · apply mul_left_cancel₀ (show (2:F) ≠ 0 by decide)
    linear_combination hm - h.second*hj + h.product*hi
  · linear_combination hn - h.second*hf + h.product*hj

theorem pulse_power (h : Three) (n : Panel) :
    tide h n.points 0 = n.total^3-3*n.total*qa n-3*qb n+h.second*n.total-4*h.product := by
  simp only [tide,n.sum,SevenFive.pulse,cubic,Panel.total,qa,qb]
  ring

theorem joint_newton (d : Split n c s a v w r f g) (h₀ : tide h n.points 0 = 0) :
    NewtonZero h.second h.product s a v w r := by
  rw [pulse_power,d.ns,d.na,d.nb] at h₀
  unfold NewtonZero
  linear_combination h₀

theorem fourth_weighted (h : Three) (n : Panel) :
    tide h n.points 4 = n.total*tide h n.points 3 -
      qa n*tide h n.points 2 - qb n*tide h n.points 1 - qc n*tide h n.points 0 := by
  simp only [tide,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  linear_combination SevenFive.pulse h t*quartic n ht

theorem joint_weighted {k : F} (d : Split n c s a v w r f g)
    (h₀ : tide h n.points 0 = 0) (h₂ : tide h n.points 2 = 0)
    (hk : tide h n.points 3 = k*tide h n.points 1) (rs : Residues s a v w r f g k) :
    tide h n.points 4 = w*tide h n.points 1 := by
  rw [fourth_weighted,d.ns,d.nb,h₀,h₂,hk]
  linear_combination tide h n.points 1*rs.cubic

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
