module

public import Cyc22PaleyEightNoSpareFourBalance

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

namespace FourCut

open FiveCut

/-- The three consecutive recurrences for a moment column,
with orders zero and one already zero. -/
structure Rec (s b c d p r u v w : F) : Prop where
  fourth : u - s*r + b*p = 0
  fifth : v - s*u + b*r + c*p = 0
  sixth : w - s*v + b*u + c*r + d*p = 0

theorem recurrence {T : Keys} {s b c d : F} (t : FourRoots T s b c d)
    (m : CentralFold.TripleJets.Labels) (i : ℕ) :
    powerAt T m (i+4) - s * powerAt T m (i+3) + b * powerAt T m (i+2) +
      c * powerAt T m (i+1) + d * powerAt T m i = 0 := by
  simp only [powerAt,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x hx => ?_
  have e := (t x).mp hx
  unfold cut4 at e
  simp only [pow_add,pow_one]
  linear_combination (x^i*weight m x)*e

theorem recurrence_low {T : Keys} {s b c d : F} (t : FourRoots T s b c d)
    {m : CentralFold.TripleJets.Labels} (a : powerAt T m 0 = 0) (b₁ : powerAt T m 1 = 0) :
    Rec s b c d (powerAt T m 2) (powerAt T m 3) (powerAt T m 4)
      (powerAt T m 5) (powerAt T m 6) := by
  constructor
  · have e : powerAt T m 4 - s*powerAt T m 3 + b*powerAt T m 2 +
        c*powerAt T m 1 + d*powerAt T m 0 = 0 := recurrence t m 0
    simpa only [a,b₁,mul_zero,add_zero] using e
  · have e : powerAt T m 5 - s*powerAt T m 4 + b*powerAt T m 3 +
        c*powerAt T m 2 + d*powerAt T m 1 = 0 := recurrence t m 1
    simpa only [b₁,mul_zero,add_zero] using e
  exact recurrence t m 2

theorem Rec.flip {s b c d p r u v w : F} (h : Rec s b c d (-p) (-r) (-u) (-v) (-w)) :
    Rec s b c d p r u v w := by
  constructor
  · linear_combination -h.fourth
  · linear_combination -h.fifth
  linear_combination -h.sixth

theorem concur {X Y C D : Keys} (f : Normal X Y C D)
    {m : CentralFold.TripleJets.Labels} (hm : Clean m) (e : Sites m = missing X Y)
    (a : powerAt Y m 0 = 0) (b₁ : powerAt Y m 1 = 0)
    {s b c d : F} (t : FourRoots X s b c d) :
    Rec s b c d (powerAt Y m 2) (powerAt Y m 3) (powerAt Y m 4)
      (powerAt Y m 5) (powerAt Y m 6) := by
  have u := recurrence_low t (m := m)
    (by rw [balance f hm e 0 (by decide),a,neg_zero])
    (by rw [balance f hm e 1 (by decide),b₁,neg_zero])
  rw [balance f hm e 2 (by decide),balance f hm e 3 (by decide),
    balance f hm e 4 (by decide),balance f hm e 5 (by decide),
    balance f hm e 6 (by decide)] at u
  exact u.flip

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
