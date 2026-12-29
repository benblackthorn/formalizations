module

import Cyc22RestNonsquare
public import Cyc22PaleyBandEightFifthDifferences

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming tenth_power → power_ten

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

variable {Q E R x : F} {p : Panel}

theorem q_remainder (hx : x ≠ 0) (h : x^4+Q*x^2+E*x+R = 0) :
    E*(2*R-3*Q^2)*x^3+(Q^4-3*Q^2*R-3*Q*E^2+R^2)*x^2+
      (Q^3-4*Q*R-E^2)*E*x+(Q^3*R-2*Q*R^2-E^2*R-1) = 0 := by
  linear_combination power_ten hx -
    (x^6-Q*x^4-E*x^3+(Q^2-R)*x^2+2*Q*E*x-Q^3+2*Q*R+E^2)*h

theorem quartic_pieces (hz : 0 ∉ p.points) (hs : p.total = 0) :
    qb p*(2*qc p-3*(qa p)^2) = 0 ∧
      (qa p)^4-3*(qa p)^2*qc p-3*qa p*(qb p)^2+(qc p)^2 = 0 := by
  have ht (t : F) (h : t ∈ p.points) :
      t^4 + qa p*t^2 + qb p*t + qc p = 0 := by
    simpa only [hs,zero_mul,sub_zero] using quartic p h
  exact quartic_comparison p (fun x hx =>
    q_remainder (fun h => hz (h ▸ hx)) (ht x hx))

theorem qlive (hz : 0 ∉ p.points) (hs : p.total = 0) :
    qc p ≠ 0 ∧ qa p ≠ 0 := by
  have hr : qc p ≠ 0 := by
    intro h
    unfold qc at h
    apply hz
    rw [Panel.mem]
    simp only [mul_eq_zero,or_assoc] at h
    exact h.imp Eq.symm (fun h => h.imp Eq.symm fun h => h.imp Eq.symm Eq.symm)
  refine ⟨hr,?_⟩
  intro h
  have ht := (quartic_pieces hz hs).2
  rw [h] at ht
  apply pow_ne_zero 2 hr
  linear_combination ht

theorem ratio_either (hz : 0 ∉ p.points) (hs : p.total = 0) :
    qc p = 9*(qa p)^2 ∨ qc p = 5*(qa p)^2 ∨ qc p = 7*(qa p)^2 := by
  obtain ⟨ha,hb⟩ := quartic_pieces hz hs
  rcases mul_eq_zero.mp ha with he|he
  · rw [he] at hb
    have hm : (qc p-9*(qa p)^2)*(qc p-5*(qa p)^2) = 0 := by
      have char11 : (11 : F) = 0 := by decide
      linear_combination hb + (4*(qa p)^4-(qa p)^2*qc p)*char11
    rcases mul_eq_zero.mp hm with h|h
    · exact .inl (sub_eq_zero.mp h)
    · exact .inr (.inl (sub_eq_zero.mp h))
  · right; right
    apply mul_left_cancel₀ (show (2:F) ≠ 0 by decide)
    have char11 : (11 : F) = 0 := by decide
    linear_combination he - (qa p)^2*char11

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
