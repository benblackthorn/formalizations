module

public import Cyc22PaleyBandSixUpperTables
import Mathlib.Algebra.Polynomial.Eval.Coeff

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

/-- Polynomial over the residue field representing a jet. -/
abbrev Jet := Polynomial F
/-- Divisibility of a polynomial by the tenth power of the variable. -/
abbrev Ten (p : Jet) := (Polynomial.X : Jet)^10 ∣ p

theorem transport {s t : Jet} (e : Ten s) (h : t = s) : Ten t := h.symm ▸ e

variable {M L : Keys}

/-- Signed vanishing through degree nine for four major and two minor rows. -/
structure FourJet (u : IntegralDual M) (v : IntegralDual L) (P N : Keys)
    (a b c h d e : Jet) : Prop where
  unit : h.coeff 0 ≠ 0
  plus : ∀ x ∈ P, Ten (normalRow u 0 x * a + normalRow u 1 x * b +
    normalRow u 2 x * c + normalRow u 3 x * h + normalRow v 0 x * d + normalRow v 1 x * e)
  minus : ∀ x ∈ N, Ten (normalRow u 0 x * a + normalRow u 1 x * b +
    normalRow u 2 x * c + normalRow u 3 x * h - normalRow v 0 x * d - normalRow v 1 x * e)

/-- Signed vanishing through degree nine for five major rows and one minor row. -/
structure FiveJet (u : IntegralDual M) (v : IntegralDual L) (P N : Keys)
    (a b c d e h : Jet) : Prop where
  unit : h.coeff 0 ≠ 0
  plus : ∀ x ∈ P, Ten (normalRow u 0 x * a + normalRow u 1 x * b +
    normalRow u 2 x * c + normalRow u 3 x * d + normalRow u 4 x * e + normalRow v 0 x * h)
  minus : ∀ x ∈ N, Ten (normalRow u 0 x * a + normalRow u 1 x * b +
    normalRow u 2 x * c + normalRow u 3 x * d + normalRow u 4 x * e - normalRow v 0 x * h)

theorem zero_grade (u : IntegralDual M) {f : Jet} (hf : f.coeff 0 ≠ 0) :
    (adjust u 0 4 f).coeff 0 ≠ 0 := by
  have eq : adjust u 0 4 f = unitFactor^4 * adjust u 0 0 f := by
    simp only [adjust,Nat.sub_zero,pow_zero,mul_one]
    rw [mul_comm _ (unitFactor^4),mul_assoc]
  have hu := adjust_unit u (r := 0) (by decide) hf
  rw [eq,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,Polynomial.eval_pow,
    ← Polynomial.coeff_zero_eq_eval_zero,unitFactor_zero,one_pow,one_mul,
    ← Polynomial.coeff_zero_eq_eval_zero]
  exact hu

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
