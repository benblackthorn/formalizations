module

public import Cyc22PaleyBandSixUpperLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

/-- The coefficient pair describes T^3+A*T−B on the given three sites. -/
structure Three (P : Keys) (A B : F) : Prop where
  size : P.card = 3
  root : ∀ x ∈ P, x^3 + A*x - B = 0

/-- Field coefficients indexed by a single nonnegative degree. -/
abbrev Strip := ℕ → F

namespace Reduce

variable (A B : F) (w : Strip)

/-- Reduced coefficient at index 7 in the high-degree strip elimination. -/
abbrev q7 := w 7 - A*w 9
/-- Reduced coefficient at index 6 in the high-degree strip elimination. -/
abbrev q6 := w 6 - A*w 8 + B*w 9
/-- Reduced coefficient at index 5 in the high-degree strip elimination. -/
abbrev q5 := w 5 - A*q7 A w + B*w 8
/-- Reduced coefficient at index 4 in the high-degree strip elimination. -/
abbrev q4 := w 4 - A*q6 A B w + B*q7 A w
/-- Reduced coefficient at index 3 in the high-degree strip elimination. -/
abbrev q3 := w 3 - A*q5 A B w + B*q6 A B w

/-- Recovered low coefficient at index 0 from the reduced strip. -/
abbrev r0 := B*q3 A B w
/-- Recovered low coefficient at index 1 from the reduced strip. -/
abbrev r1 := B*q4 A B w - A*q3 A B w
/-- Recovered low coefficient at index 2 from the reduced strip. -/
abbrev r2 := B*q5 A B w - A*q4 A B w

theorem telescope (x : F) (h : w 10 = 0) :
    (∑ i ∈ Finset.range 11, w i * x^i) =
    w 0+r0 A B w + (w 1+r1 A B w)*x + (w 2+r2 A B w)*x^2 +
      (x^3+A*x-B)*(q3 A B w + q4 A B w*x + q5 A B w*x^2 +
        q6 A B w*x^3 + q7 A w*x^4 + w 8*x^5 + w 9*x^6) := by
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,h,zero_mul,zero_add,add_zero,
    r0,r1,r2,q3,q4,q5,q6,q7]
  ring

theorem solve {P : Keys} (h : Three P A B) (hh : w 10 = 0)
    (hz : ∀ x ∈ P, (∑ i ∈ Finset.range 11, w i * x^i) = 0) :
    w 0+r0 A B w = 0 ∧ w 1+r1 A B w = 0 ∧ w 2+r2 A B w = 0 := by
  refine quadratic_cut h.size _ _ _ ?_
  intro x hx
  have e := hz x hx
  rw [telescope A B w x hh,h.root x hx,zero_mul,add_zero] at e
  exact e

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
