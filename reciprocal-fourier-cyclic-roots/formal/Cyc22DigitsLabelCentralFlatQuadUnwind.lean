module

import Mathlib.Algebra.BigOperators.Field
public import Cyc22DigitsLabelCentralFlatJetConvolution
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.IntervalCases

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open TripleJets
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

/-- Factorially normalized integer-row moments. Only degrees at
most ten are used in identities requiring an invertible factorial. -/
abbrev jet (a : CoeffRow) (n : ℕ) := sample a n / (n.factorial : F)

theorem unit_fact (hn : n ≤ 10) : (n.factorial : F) ≠ 0 := by
  interval_cases n <;> decide

theorem jet_eval (a : CoeffRow) (hn : n ≤ 10) :
    jet a n * (n.factorial : F) = sample a n :=
  div_mul_cancel₀ _ (unit_fact hn)

theorem jet_prod (a b : CoeffRow) (hn : n ≤ 10) :
    jet (conv a b) n = ∑ i ∈ Finset.range (n+1), jet a i * jet b (n-i) := by
  apply mul_right_cancel₀ (unit_fact hn)
  rw [jet_eval _ hn,sample_conv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hh : (n.choose i : F) * (i.factorial : F) * ((n-i).factorial : F) =
      (n.factorial : F) := by
    rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial h]
  calc
    _ = (jet a i * (i.factorial : F)) * (jet b (n-i) * ((n-i).factorial : F)) *
        n.choose i := by
      rw [jet_eval a (h.trans hn),jet_eval b (show n-i ≤ 10 by omega)]
    _ = _ := by rw [← hh]; ring

theorem jet_add (a b : CoeffRow) (n : ℕ) : jet (a+b) n = jet a n + jet b n := by
  rw [jet,sample,map_add,add_div]

theorem jet_sub (a b : CoeffRow) (n : ℕ) : jet (a-b) n = jet a n - jet b n := by
  rw [jet,sample,map_sub,sub_div]

theorem jet_sum {I : Type} (S : Finset I) (f : I → CoeffRow) (n : ℕ) :
    jet (∑ i ∈ S, f i) n = ∑ i ∈ S, jet (f i) n := by
  simp only [jet,sample,map_sum,Finset.sum_div]

theorem jet_scale (c : ℤ) (a : CoeffRow) (n : ℕ) :
    jet (multiple c a) n = (c : F) * jet a n := by
  simp only [jet,sample,multiple_at,mul_div_assoc]

theorem jet_spot (x : F) (n : ℕ) : jet (spot x) n = x^n / (n.factorial : F) := by
  rw [jet,sample,pair_spot]

/-- Difference of unit point masses at one and zero. -/
abbrev dash := spot 1 - spot 0

theorem dash_zero : jet dash 0 = 0 := by
  rw [dash,jet_sub,jet_spot,jet_spot]; norm_num

theorem dash_one : jet dash 1 = 1 := by
  rw [dash,jet_sub,jet_spot,jet_spot]; norm_num

theorem dash_mass : massAt dash = 0 := by
  simp only [dash,massAt,map_sub,pair_spot,sub_self]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
