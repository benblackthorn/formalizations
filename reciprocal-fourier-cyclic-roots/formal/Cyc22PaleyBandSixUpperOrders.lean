module

public import Cyc22IntegralPowers
public import Cyc22PaleyBandSixUpperSeries
import Mathlib.Algebra.Polynomial.Div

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

/-- Field coefficients indexed by a level and a degree. -/
abbrev Tape :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.IntegralJet.Digits

/-- Evaluation of the first eleven terms at a given level. -/
@[expose] def evaluation (f : Tape) (j : ℕ) (x : F) :=
  ∑ n ∈ Finset.range 11, f j n * x^n

/-- Signed evaluation identities through a fixed level on the two key sets. -/
structure Levels (P N : Keys) (h : ℕ) (f g : Tape) : Prop where
  plus : ∀ j ≤ h, ∀ x ∈ P, evaluation f j x + evaluation g j x = 0
  minus : ∀ j ≤ h, ∀ x ∈ N, evaluation f j x - evaluation g j x = 0

variable {M L P N : Keys} {u : IntegralDual M} {v : IntegralDual L}
variable {a b : Weights}

theorem signed_levels (s : SignedBundle u v P N a b) {h : ℕ}
    (hm : M.card + h ≤ 11) (hl : L.card + h ≤ 11) (hh : h < 10) :
    Levels P N h (pick u a) (pick v b) := by
  constructor
  · intro j hj x hx
    have e := Polynomial.X_pow_dvd_iff.mp (s.plus x hx) j (by omega)
    rw [Polynomial.coeff_add,bundle_coeff u a x (j := j) (by omega),
      bundle_coeff v b x (j := j) (by omega)] at e
    exact e
  · intro j hj x hx
    have e := Polynomial.X_pow_dvd_iff.mp (s.minus x hx) j (by omega)
    rw [Polynomial.coeff_sub,bundle_coeff u a x (j := j) (by omega),
      bundle_coeff v b x (j := j) (by omega)] at e
    exact e

open Legendre.Kary.Signed.C22PrimeNewton renaming factorial_unit → factorial_ne

theorem unpaid (u : IntegralDual M) (a : Weights) {j n : ℕ} (hn : n < 11) :
    (n.factorial : F) * pick u a j n = power u a (n+10-j) n := by
  rw [pick,mul_comm,div_mul_cancel₀ _ (factorial_ne hn)]

/-- Factorially weighted entry read at a backward offset. -/
@[expose] def back (f : Tape) (j n d : ℕ) :=
  if d ≤ j then ((n-d).factorial : F) * f (j-d) (n-d) else 0

theorem calibrated (u : IntegralDual M) (a : Weights)
    {j n d : ℕ} (hn : n < 11) (hr : n < M.card+j) (hd : d ≤ n) :
    power u a (n+10-j) (n-d) = back (pick u a) j n d := by
  by_cases h : d ≤ j
  · rw [back,ite_eq_left h,unpaid u a (j := j-d) (n := n-d) (by omega),
      show n-d+10-(j-d) = n+10-j by omega]
  · rw [back,ite_eq_right h,power_low u a (n+10-j) (n := n-d) (by omega),dial,
      ite_eq_right (by omega : ¬ n+10-j ≤ n-d+10)]

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
