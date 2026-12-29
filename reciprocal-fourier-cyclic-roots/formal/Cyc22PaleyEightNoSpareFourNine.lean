module

public import Cyc22PaleyEightNoSpareFourRowSplit

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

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

open Polynomial

theorem term_degree (a : F) (i : ℕ) (hi : i ≤ 9) :
    (Polynomial.C a * X^i).natDegree ≤ 9 := by
  apply natDegree_mul_le.trans
  rw [natDegree_C,natDegree_X_pow,zero_add]
  exact hi

/-- After x¹¹=x, the residual polynomial has degree at most nine.
Read the seven needed coefficients on the whole prime field. -/
theorem compare9 (a b c d e f g h i j : F)
    (z : ∀ t : F, t^11 + a*t^9 + b*t^8 + c*t^7 + d*t^6 +
      e*t^5 + f*t^4 + g*t^3 + h*t^2 + i*t + j = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
  let p : Polynomial F :=
    C a * X^9 + C b * X^8 + C c * X^7 + C d * X^6 + C e * X^5 +
    C f * X^4 + C g * X^3 + C h * X^2 + C (i+1) * X^1 + C j * X^0
  have degree : p.natDegree ≤ 9 := by
    unfold p
    refine natDegree_add_le_of_degree_le ?_ (term_degree _ _ (by decide))
    refine natDegree_add_le_of_degree_le ?_ (term_degree _ _ (by decide))
    refine natDegree_add_le_of_degree_le ?_ (term_degree _ _ (by decide))
    refine natDegree_add_le_of_degree_le ?_ (term_degree _ _ (by decide))
    refine natDegree_add_le_of_degree_le ?_ (term_degree _ _ (by decide))
    refine natDegree_add_le_of_degree_le ?_ (term_degree _ _ (by decide))
    refine natDegree_add_le_of_degree_le ?_ (term_degree _ _ (by decide))
    refine natDegree_add_le_of_degree_le ?_ (term_degree _ _ (by decide))
    refine natDegree_add_le_of_degree_le ?_ (term_degree _ _ (by decide))
    exact term_degree _ _ (by decide)
  have hp : p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p Finset.univ
    · intro x _
      have r := z x
      rw [ZMod.pow_card] at r
      simp only [p,eval_add,eval_mul,eval_C,eval_pow,eval_X]
      linear_combination r
    rw [Finset.card_univ,ZMod.card]
    omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [p,coeff_C_mul_X_pow,-map_add,-pow_one] using
      congrArg (fun l : Polynomial F => l.coeff 9) hp
  · simpa [p,coeff_C_mul_X_pow,-map_add,-pow_one] using
      congrArg (fun l : Polynomial F => l.coeff 8) hp
  · simpa [p,coeff_C_mul_X_pow,-map_add,-pow_one] using
      congrArg (fun l : Polynomial F => l.coeff 7) hp
  · simpa [p,coeff_C_mul_X_pow,-map_add,-pow_one] using
      congrArg (fun l : Polynomial F => l.coeff 6) hp
  · simpa [p,coeff_C_mul_X_pow,-map_add,-pow_one] using
      congrArg (fun l : Polynomial F => l.coeff 5) hp
  · simpa [p,coeff_C_mul_X_pow,-map_add,-pow_one] using
      congrArg (fun l : Polynomial F => l.coeff 4) hp
  simpa [p,coeff_C_mul_X_pow,-map_add,-pow_one] using
      congrArg (fun l : Polynomial F => l.coeff 3) hp

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
