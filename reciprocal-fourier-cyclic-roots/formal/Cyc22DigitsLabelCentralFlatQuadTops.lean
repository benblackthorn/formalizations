module

import Cyc22EraseSplitPower
public import Cyc22DigitsLabelCentralFlatQuadTrace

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

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (S : Keys) (i : ℕ)

theorem trace_low (h : i + 2*S.card < 10) : footprint S i = 0 := by
  induction S using Finset.induction_on generalizing i with
  | empty =>
    rw [empty_trace]
    exact small_trace i (by omega)
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    rw [step_trace ha,ih (i+2) (by omega),ih (i+1) (by omega),ih i (by omega)]; ring

theorem trace_edge (h : i + 2*S.card = 10) : footprint S i = -1 := by
  induction S using Finset.induction_on generalizing i with
  | empty =>
    rw [Finset.card_empty] at h
    rw [empty_trace,show i = 10 by omega,trace_ten]
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    rw [step_trace ha,ih (i+2) (by omega),trace_low S (i+1) (by omega),
      trace_low S i (by omega)]; ring

theorem trace_first (h : i + 2*S.card = 11) :
    footprint S i = 2*(∑ x ∈ S, x) := by
  induction S using Finset.induction_on generalizing i with
  | empty =>
    rw [Finset.card_empty] at h
    rw [empty_trace,show i = 11 by omega,trace_eleven,Finset.sum_empty,mul_zero]
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    rw [step_trace ha,ih (i+2) (by omega),trace_edge S (i+1) (by omega),
      trace_low S i (by omega),Finset.sum_insert ha]; ring

/-- Includes the degree-10 contribution. Only degrees below
ten have zero field sum without an additional reduction. -/
theorem trace_second (h : i + 2*S.card = 12) :
    footprint S i = (∑ x ∈ S, x^2) - 2*(∑ x ∈ S, x)^2 := by
  induction S using Finset.induction_on generalizing i with
  | empty =>
    rw [Finset.card_empty] at h
    rw [empty_trace,show i = 12 by omega,trace_twelve,Finset.sum_empty,Finset.sum_empty]; ring
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    rw [step_trace ha,ih (i+2) (by omega),trace_first S (i+1) (by omega),
      trace_edge S i (by omega),Finset.sum_insert ha,Finset.sum_insert ha]; ring

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
