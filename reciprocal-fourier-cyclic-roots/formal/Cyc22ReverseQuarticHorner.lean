module

public import Cyc22ReverseQuarticUnits
import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Strip five upper coefficients after using the degree-ten bound on the eleven roots. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
namespace Quartic

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open Polynomial

/-- Adjoin a new constant coefficient and shift existing coefficients up one degree. -/
@[expose] noncomputable def consCoeff (a : F) (p : Polynomial F) : Polynomial F :=
  C a + X*p

theorem raise_bound {p : Polynomial F} {n : ℕ} {a : F} (h : p.natDegree ≤ n) :
    (consCoeff a p).natDegree ≤ n+1 := by
  unfold consCoeff
  refine natDegree_add_le_of_degree_le ?_ (natDegree_mul_le.trans ?_)
  · rw [natDegree_C]; omega
  · rw [natDegree_X]; omega

theorem peel {a : F} {p : Polynomial F} (h : consCoeff a p = 0) : a = 0 ∧ p = 0 := by
  have e := congrArg (fun f : Polynomial F => f.eval 0) h
  have ha : a = 0 := by
    simpa only [consCoeff,eval_add,eval_mul,eval_C,eval_X,zero_mul,add_zero,eval_zero] using e
  rw [consCoeff,ha,map_zero,zero_add] at h
  exact ⟨ha,(mul_eq_zero.mp h).resolve_left X_ne_zero⟩

theorem vanishing_top (d₀ d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ d₉ : F)
    (h : ∀ t : F, d₀ + t*(d₁ + t*(d₂ + t*(d₃ + t*(d₄ + t*(d₅ +
        t*(d₆ + t*(d₇ + t*(d₈ + t*d₉)))))))) = 0) :
    d₉ = 0 ∧ d₈ = 0 ∧ d₇ = 0 ∧ d₆ = 0 ∧ d₅ = 0 := by
  let P := consCoeff d₀ (consCoeff d₁ (consCoeff d₂ (consCoeff d₃ (consCoeff d₄
    (consCoeff d₅ (consCoeff d₆ (consCoeff d₇ (consCoeff d₈ (consCoeff d₉ 0)))))))))
  have hd : P.natDegree ≤ 10 := by
    unfold P
    exact raise_bound (raise_bound (raise_bound (raise_bound (raise_bound
      (raise_bound (raise_bound (raise_bound (raise_bound (raise_bound natDegree_zero.le)))))))))
  have hz : P = 0 := by
    refine P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Finset.univ ?_ ?_
    · intro t _
      simpa only [P,consCoeff,eval_add,eval_mul,eval_C,eval_X,eval_zero,mul_zero,
        add_zero] using h t
    · rw [Finset.card_univ, show Fintype.card F = 11 from ZMod.card 11]
      omega
  have h₄ := peel (peel (peel (peel (peel hz).2).2).2).2
  have h₅ := peel h₄.2
  have h₆ := peel h₅.2
  have h₇ := peel h₆.2
  have h₈ := peel h₇.2
  have h₉ := peel h₈.2
  exact ⟨h₉.1,h₈.1,h₇.1,h₆.1,h₅.1⟩

end Quartic
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
end
