module

public import Cyc22DigitsLabelCentralFlatJetWindowHigh
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem small_trace (j : ℕ) (hj : j < 10) : (∑ x : F, x^j) = 0 := by
  apply FiniteField.sum_pow_lt_card_sub_one
  rw [ZMod.card]
  exact hj

theorem trace_eleven : (∑ x : F, x^11) = 0 := by
  have he (x : F) : x^11 = x^1 := by rw [ZMod.pow_card,pow_one]
  exact (Finset.sum_congr rfl (fun x _ => he x)).trans (small_trace 1 (by decide))

theorem trace_twelve : (∑ x : F, x^12) = 0 := by
  have he (x : F) : x^12 = x^2 := by
    rw [show x^12 = x^11*x by ring,ZMod.pow_card,sq]
  exact (Finset.sum_congr rfl (fun x _ => he x)).trans (small_trace 2 (by decide))

/-- The single variable x is the original column key. -/
abbrev footprint (S : Keys) (i : ℕ) :=
  ∑ x : F, ((nodesAt S).eval x)^2*x^i

theorem empty_trace (i : ℕ) : footprint ∅ i = ∑ x : F, x^i := by
  simp only [footprint,nodesAt,Lagrange.nodal_empty,Polynomial.eval_one,one_pow,one_mul]

theorem step_trace {S : Keys} {a : F} (ha : a ∉ S) (i : ℕ) :
    footprint (insert a S) i =
      footprint S (i+2) - 2*a*footprint S (i+1) + a^2*footprint S i := by
  unfold footprint
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [nodesAt,Lagrange.nodal_insert_eq_nodal ha,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C,id_eq,pow_add]
  ring

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
