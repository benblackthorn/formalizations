module

public import Cyc22CenteredReadback

/-! Consume the coefficient comparisons before reducing the denominators modulo eleven. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
namespace Upper

/-- Coefficients of the quotient at order two; then the frequency-five and -seven
coefficients at order three and the frequency-six and -eight ones at order four. -/
structure Coefficients where
  /-- Quadratic coefficient in the leading comparison. -/
  q₂ : F
  /-- Linear coefficient in the leading comparison. -/
  q₁ : F
  /-- Fifth-index coefficient in the cubic comparison. -/
  f₅ : F
  /-- Seventh-index coefficient in the cubic comparison. -/
  f₇ : F
  /-- Minor coefficient in the cubic comparison. -/
  h₃ : F
  /-- Sixth-index coefficient in the quartic comparison. -/
  f₆ : F
  /-- Eighth-index coefficient in the quartic comparison. -/
  f₈ : F
  /-- Minor coefficient in the fourth-order comparison. -/
  h₄ : F

/-- Leading, cubic and quartic coefficient comparisons for the centred configuration. -/
structure Comparisons (j : Jet) (x : Coefficients) : Prop where
  sixTop : 42 * x.q₂ = -j.u
  sixNext : 30 * (x.q₁ + j.t * x.q₂) = -j.t * j.u
  threeTop : 12 * x.q₂ = -j.E
  threeNext : 6 * (x.q₁ - j.r * x.q₂) = j.r * j.E
  cubicFive : 20 * x.f₅ = j.v
  cubicSeven : 336 * x.f₇ = j.v
  cubicMinor : 60 * x.h₃ = j.J
  cubicDiff : x.f₅ - x.f₇ = 5 * x.h₃
  fourthSix : 840 * x.f₆ = -120 * j.u * x.q₂ - 6 * j.w
  fourthEight : 3024 * x.f₈ = j.u ^ 2 - j.w
  fourthMinor : 360 * x.h₄ = j.E ^ 2
  fourthDiff : x.f₆ - x.f₈ = 5 * x.h₄

theorem second_comparison {j : Jet} {x : Coefficients} (h : Comparisons j x) :
    12 * j.u = 42 * j.E ∧ 30 * (j.r - j.t) * j.E = -12 * j.t * j.u := by
  constructor
  · linear_combination 12 * h.sixTop - 42 * h.threeTop
  · linear_combination 12 * h.sixNext - 60 * h.threeNext -
      30 * (j.r + j.t) * h.threeTop

theorem third_comparison {j : Jet} {x : Coefficients} (h : Comparisons j x) :
    3 * j.v = j.J := by
  have h₅ : x.f₅ = 5 * j.v := by
    rw [← h.cubicFive, ← mul_assoc, show (5 : F) * 20 = 1 by decide, one_mul]
  have h₇ : x.f₇ = 2 * j.v := by
    rw [← h.cubicSeven, ← mul_assoc, show (2 : F) * 336 = 1 by decide, one_mul]
  have h₃ := h.cubicMinor
  rw [show (60 : F) = 5 by decide] at h₃
  have e := h.cubicDiff
  rw [h₅, h₇, h₃] at e
  linear_combination e

private theorem sixth_at_four {j : Jet} {x : Coefficients}
    (l : Lower j) (h : Comparisons j x) : x.f₆ = 6 * j.E ^ 2 + 4 * j.w := by
  have hq := h.threeTop
  rw [show (12 : F) = 1 by decide, one_mul] at hq
  have e := h.fourthSix
  rw [row_second l, hq, show (-120 : F) = 1 by decide,
    show (840 : F) = 4 by decide] at e
  calc
    _ = 3 * (4 * x.f₆) := by
      rw [← mul_assoc, show (3 : F) * 4 = 1 by decide, one_mul]
    _ = 6 * j.E ^ 2 + (-18 : F) * j.w := by linear_combination 3 * e
    _ = _ := by rw [show (-18 : F) = 4 by decide]

theorem fourth_comparison {j : Jet} {x : Coefficients} (l : Lower j)
    (h : Comparisons j x) : 10 * j.E ^ 2 + 3 * j.w = 2 * j.E ^ 2 := by
  have he := h.fourthEight
  rw [row_second l, show (3024 : F) = -1 by decide] at he
  have hg : 5 * x.h₄ = 2 * j.E ^ 2 := by
    rw [← h.fourthMinor, ← mul_assoc, show (2 : F) * 360 = 5 by decide]
  have e := h.fourthDiff
  rw [sixth_at_four l h, hg] at e
  linear_combination e - he

end Upper
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.EvenCenter
