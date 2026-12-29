module

public import Cyc22PaleyBandSixUpperOrders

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

/-- Quartic power relation on the major residue set. -/
abbrev Quartic (M : Keys) (m a b c : F) :=
  ∀ x ∈ M, x^4 = m*x^3 - a*x^2 - b*x - c

/-- Quintic power relation on the major residue set. -/
abbrev Quintic (M : Keys) (m a b c d : F) :=
  ∀ x ∈ M, x^5 = m*x^4 - a*x^3 - b*x^2 - c*x - d

/-- Level-dependent bound above which the tape coefficients vanish. -/
abbrev outsideDegree (n : ℕ) (f : Tape) := ∀ j r, n+j ≤ r → f j r = 0

/-- Normalization and recurrence conditions for the four-row tape. -/
structure FourRule (f : Tape) (m a b c : F) : Prop where
  first : ∀ j ≤ 6, f j 3 = if j = 0 then 1 else 0
  far : outsideDegree 4 f
  step : ∀ j ≤ 6, ∀ n : ℕ, 4 ≤ n → n < 4+j →
    (n.factorial : F) * f j n = m * back f j n 1 - a * back f j n 2 -
      b * back f j n 3 - c * back f j n 4

/-- Degree and recurrence conditions for the two-row tape. -/
structure TwoRule (g : Tape) : Prop where
  far : outsideDegree 2 g
  step : ∀ j ≤ 6, ∀ n : ℕ, 2 ≤ n → n < 2+j →
    (n.factorial : F) * g j n = back g j n 2

/-- Degree and recurrence conditions for the five-row tape. -/
structure FiveRule (f : Tape) (m a b c d : F) : Prop where
  far : outsideDegree 5 f
  step : ∀ j ≤ 5, ∀ n : ℕ, 5 ≤ n → n < 5+j →
    (n.factorial : F) * f j n = m * back f j n 1 - a * back f j n 2 -
      b * back f j n 3 - c * back f j n 4 - d * back f j n 5

/-- Head normalization and coefficient constraints for the singleton tape. -/
structure OneRule (g : Tape) : Prop where
  head : ∀ j ≤ 5, g j 0 = if j = 0 then 1 else 0
  off : ∀ j, ∀ n : ℕ, 0 < n → g j n = 0

variable {M : Keys}

theorem stop_of (u : IntegralDual M) (w : Weights) {k : ℕ} (hm : M.card = k) :
    outsideDegree k (pick u w) :=
  fun _ _ h => pick_far u w (by rwa [hm])

theorem head_of (u : IntegralDual M) (w : Weights) {r : ℕ} (hr : r < M.card)
    (hw : w r = 1) (j : ℕ) (hj : j ≤ 6) :
    pick u w j r = if j = 0 then 1 else 0 := by
  rw [pick_low u w (j := j) (by omega) hr,hw,Polynomial.coeff_one]

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
