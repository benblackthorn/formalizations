module

public import Cyc22IntegralLeadingFace

/-! The same two leading polynomials control every later order without choosing a quotient. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

variable {Q : Quad} {f g : Digits}

theorem view_step (a : ℕ → F) (n : ℕ) (z : F) :
    view a (n + 1) z = view a n z + a n * z ^ n :=
  Finset.sum_range_succ _ _

theorem view_one (a : ℕ → F) (z : F) : view a 1 z = a 0 := by
  rw [view, Finset.sum_range_one, pow_zero, mul_one]

theorem Frames.cross (h : Frames Q f g) {j : ℕ} (hj : j ≤ 4) :
    ∀ z ∈ singletons Q,
      view (f j) (5 + j) z * (g 0 0 + g 0 1 * z) -
        quart (f 0 0) (f 0 1) (f 0 2) (f 0 3) z * view (g j) (2 + j) z = 0 := by
  intro z hz
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hz
  linear_combination (g 0 0 + g 0 1 * Q.site s) * h.both j hj s -
    view (g j) (2 + j) (Q.site s) * h.zero_pair s

/-- Initial coefficient relations linking the two digit families. -/
structure Early (f g : Digits) : Prop where
  firstTop : f 1 5 * g 0 1 = g 1 2
  firstFour : f 1 4 * g 0 1 + f 1 5 * g 0 0 = g 1 1 + f 0 3 * g 1 2
  firstThree : f 1 3 * g 0 1 + f 1 4 * g 0 0 =
    g 1 0 + f 0 3 * g 1 1 + f 0 2 * g 1 2
  firstZero : f 1 0 * g 0 0 = f 0 0 * g 1 0
  secondTop : f 2 6 * g 0 1 = g 2 3
  secondFive : f 2 5 * g 0 1 + f 2 6 * g 0 0 = g 2 2 + f 0 3 * g 2 3
  secondFour : f 2 4 * g 0 1 + f 2 5 * g 0 0 =
    g 2 1 + f 0 3 * g 2 2 + f 0 2 * g 2 3

/-- Higher-level coefficient relations linking the two digit families. -/
structure Late (f g : Digits) : Prop where
  third : (f 3 5 - f 3 7) * g 0 1 = 5 * g 3 4 + g 3 2
  fourth : (f 4 6 - f 4 8) * g 0 1 = 5 * g 4 5 + g 4 3

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
