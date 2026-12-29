module

public import Cyc22PaleySixFieldPulse
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Degree four and the missing-middle quintic use the same five
frequency columns; only the fourth frequency label differs. -/
theorem cut_five {q : C22ProjectiveRoot} {W : Keys} (hc : W.card = 5)
    (n : ℕ) (hn : n = 3 ∨ n = 5) (a b c d e : ℂ)
    (hz : ∀ u ∈ W,
      a+b*capWave q u+c*capWave q u^2+d*capWave q u^n+e*capWave q u^4 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have hv : Zeros W (ft q (pulseBank n a b c d e)) :=
    fun u hu => (pulse_read q u n a b c d e).trans (hz u hu)
  have hs : ({0,1,2,(n : F),4} : Keys).card ≤ W.card := by
    rw [hc]
    rcases hn with rfl|rfl <;> decide
  have he := prime_cut (pulse_support n a b c d e) hv hs
  have a₀ := congrFun he 0
  have b₀ := congrFun he 1
  have c₀ := congrFun he 2
  have d₀ := congrFun he (n : F)
  have e₀ := congrFun he 4
  rcases hn with rfl|rfl
  all_goals
    simp +decide [pulseBank,fourPulse,SevenOne.point] at a₀ b₀ c₀ d₀ e₀
    exact ⟨a₀,b₀,c₀,d₀,e₀⟩

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
