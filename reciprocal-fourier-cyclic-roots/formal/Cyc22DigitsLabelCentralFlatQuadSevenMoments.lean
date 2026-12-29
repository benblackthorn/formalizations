module

public import Cyc22PaleyTripleProduct
public import Cyc22DigitsLabelCentralFlatQuadSevenFrame

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

/-- Sum of the original field labels in a channel. -/
@[expose] def total (X : Keys) : F := ∑ x ∈ X, x

/-- Raw second moment, without centering or repeated labels. -/
@[expose] def second (X : Keys) : F := ∑ x ∈ X, x^2

/-- Value of the monic polynomial with these distinct roots. -/
@[expose] def roots :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.rootProduct

/-- The four terms in the field trace that are needed for two
monic factors of degree six. The factor two avoids division. -/
structure Trace (g : F → F) (d : ℕ) (s t : F) : Prop where
  below : ∀ i : ℕ, d+i < 10 → (∑ x : F, x^i*g x) = 0
  first : ∀ i : ℕ, d+i = 10 → (∑ x : F, x^i*g x) = -1
  next : ∀ i : ℕ, d+i = 11 → (∑ x : F, x^i*g x) = s
  last : ∀ i : ℕ, d+i = 12 → 2*(∑ x : F, x^i*g x) = t-s^2

private theorem field_trace (n : ℕ) (hn : n ≤ 12) :
    (∑ x : F, x^n) = if n = 10 then -1 else 0 := by
  have hall : (Finset.univ : Keys) = {0,1,2,3,4,5,6,7,8,9,10} := by decide
  have h (j : Fin 13) :
      (∑ x : F, x^j.val) = if j.val = 10 then -1 else 0 := by
    rw [hall]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    fin_cases j <;> decide
  exact h ⟨n,by omega⟩

theorem total_univ : total Finset.univ = 0 := by
  simpa only [total,pow_one,ite_eq_right (by decide : (1:ℕ) ≠ 10)] using
    field_trace 1 (by decide)

theorem second_univ : second Finset.univ = 0 := by
  simpa only [second,ite_eq_right (by decide : (2:ℕ) ≠ 10)] using
    field_trace 2 (by decide)

theorem unit_trace : Trace (fun _ => 1) 0 0 0 := by
  constructor <;> intro i hi <;> simp only [mul_one,field_trace i (by omega)]
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega)]
    ring

private theorem step_sum (g : F → F) (a : F) (i : ℕ) :
    (∑ x : F, x^i*((x-a)*g x)) =
    (∑ x : F, x^(i+1)*g x) - a*(∑ x : F, x^i*g x) := by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem Trace.step {g : F → F} {d : ℕ} {s t : F}
    (h : Trace g d s t) (a : F) :
    Trace (fun x => (x-a)*g x) (d+1) (a+s) (a^2+t) := by
  constructor <;> intro i hi <;> rw [step_sum]
  · rw [h.below (i+1) (by omega),h.below i (by omega)]
    ring
  · rw [h.first (i+1) (by omega),h.below i (by omega)]
    ring
  · rw [h.next (i+1) (by omega),h.first i (by omega)]
    ring
  · rw [mul_sub,h.last (i+1) (by omega),h.next i (by omega)]
    ring

theorem Trace.group {g : F → F} {d : ℕ} {s t : F}
    (h : Trace g d s t) (X : Keys) :
    Trace (fun x => roots X x * g x) (X.card+d) (total X+s) (second X+t) := by
  induction X using Finset.induction_on with
  | empty => simpa [roots,rootProduct,total,second] using h
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha,show S.card+1+d=S.card+d+1 by omega]
    simpa only [roots,rootProduct,total,second,Finset.prod_insert ha,Finset.sum_insert ha,
      mul_assoc,add_assoc] using ih.step a

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
