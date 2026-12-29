module

public import Cyc22PaleyEightNoSpareRepeatCompare

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace Repeated

open FiveCut FourCut

/-- Mean displacement of the opposite quartet. -/
abbrev phase (t : Quartet) : F := mean (slots (opposite t))
/-- Quadratic moment of the five-cut profile. -/
abbrev square (t : Quartet) : F := (FiveCut.profile t).q
/-- Cubic moment of the five-cut profile. -/
abbrev cube (t : Quartet) : F := (FiveCut.profile t).u

variable {E : Keys} {m : CentralFold.TripleJets.Labels} {t : Quartet}

theorem EqualPrices.weighted (f : EqualPrices E m t) {n : ℕ} (p : n ≤ 4)
    (k a b c d : F)
    (g : ∀ x, k*gap t m n x = a*(x^4*weight m x) + b*(x^3*weight m x) +
      c*(x^2*weight m x) + d*(x^1*weight m x)) :
    a*powerAt E m 4 + b*powerAt E m 3 + c*powerAt E m 2 + d*powerAt E m 1 = 0 := by
  have v := congrArg (fun z : F => k*z) (f n p)
  change k*(∑ x ∈ E, gap t m n x) = k*0 at v
  rw [Finset.mul_sum,mul_zero] at v
  simp only [g,Finset.sum_add_distrib,← Finset.mul_sum] at v
  exact v

theorem gap_one (t : Quartet) (m : CentralFold.TripleJets.Labels) (x : F) :
    gap t m 1 x = 2*(x^1*weight m x) := by
  simp only [gap,value_at,term1,argument,pow_one]
  ring

theorem EqualPrices.first (f : EqualPrices E m t) : powerAt E m 1 = 0 := by
  have e := f 1 (by decide)
  simp only [gap_one,← Finset.mul_sum] at e
  exact (mul_eq_zero.mp e).resolve_left (by decide : (2:F) ≠ 0)

theorem gap_two (t : Quartet) (m : CentralFold.TripleJets.Labels) (x : F) :
    4*gap t m 2 x = 8*phase t*(x^2*weight m x) := by
  unfold gap phase
  have p := scale_two t m (argument t 1) x
  have q := scale_two t m (argument t (-1)) x
  unfold argument at p q ⊢
  linear_combination p - q

theorem EqualPrices.second (f : EqualPrices E m t) :
    phase t * powerAt E m 2 = 0 := by
  have e := congrArg (fun z : F => 4*z) (f 2 (by decide))
  change 4*(∑ x ∈ E, gap t m 2 x) = 4*0 at e
  rw [Finset.mul_sum,mul_zero] at e
  simp only [gap_two,← Finset.mul_sum] at e
  rw [mul_assoc] at e
  exact (mul_eq_zero.mp e).resolve_left (by decide : (8:F) ≠ 0)

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
