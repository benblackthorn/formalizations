module

import Cyc22EraseSplitPower
public import Cyc22DigitsLabelCentralFlatQuadLowPrice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
public import Cyc22DigitsLabelCentralFlatQuadPins

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
  renaming ten → trace_ten

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

theorem shifted_trace {j : ℕ} (hj : j < 10) (hn : n < 10) :
    (∑ x : F, x^(10-j) * x^n) = if n = j then -1 else 0 := by
  simp only [← pow_add]
  rcases lt_trichotomy n j with h|h|h
  · rw [ite_eq_right h.ne]
    exact small_trace _ (by omega)
  · rw [ite_eq_left h,h,show 10-j+j = 10 by omega]
    exact trace_ten
  rw [ite_eq_right h.ne']
  have he (x : F) : x^(10-j+n) = x^(n-j) := by
    rw [show 10-j+n = 11+(n-j-1) by omega,pow_add,ZMod.pow_card,
      ← pow_succ',show n-j-1+1 = n-j by omega]
  exact (Finset.sum_congr rfl (fun x _ => he x)).trans (small_trace _ (by omega))

/-- Exact integer lifts of an arbitrary list of moments through
degree eight. The formula uses no enumeration of physical masks. -/
abbrev interpolate (g : ℕ → F) : CoeffRow :=
  fun x => ((∑ j ∈ Finset.range 9, -(g j) * x^(10-j)).val : ℤ)

theorem interpolate_read (g : ℕ → F) (hn : n < 9) :
    sample (interpolate g) n = g n := by
  simp only [sample,pair_eval,interpolate,Int.cast_natCast,ZMod.natCast_zmod_val,
    Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
  · rw [shifted_trace (j := n) (n := n) (by omega) (by omega),ite_eq_left rfl,neg_mul_neg,mul_one]
  intro j hj he
  have hm := Finset.mem_range.mp hj
  rw [shifted_trace (j := j) (n := n) (by omega) (by omega),ite_eq_right he.symm,mul_zero]

/-- Interpolation of the factorially scaled shifted jet entries. -/
abbrev tuner : CoeffRow :=
  interpolate (fun j => jet dash (j+1) * (j.factorial : F))

theorem tuned (hn : n < 9) : jet tuner n = jet dash (n+1) := by
  rw [jet,tuner,interpolate_read _ hn,
    mul_div_cancel_right₀ _ (unit_fact (n := n) (by omega))]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
