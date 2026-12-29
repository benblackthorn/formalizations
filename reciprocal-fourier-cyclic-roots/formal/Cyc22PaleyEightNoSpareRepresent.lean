module

public import Cyc22PaleyEightNoSpareMatrix

import Mathlib.Algebra.BigOperators.Ring.Finset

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

/-- The complex unknowns are the values of Q on the eight selected
column keys. The matrix coefficients, not Q, have integral mass zero. -/
abbrev Combination (q : C22ProjectiveRoot) (T : Keys) (Q : Signal) (x : ℂ) :=
  ∃ f : T → ℂ, (∀ i, IntegralAt q (f i) 0) ∧ x = ∑ i : T, f i * Q i

variable {q : C22ProjectiveRoot} {T : Keys} {Q : Signal} {x y : ℂ}

theorem direct (T : Keys) (Q : Signal) {t : F} (ht : t ∈ T) (h : IntegralAt q x 0) :
    Combination q T Q (x*Q t) := by
  let u : T := ⟨t,ht⟩
  refine ⟨fun i => if i = u then x else 0,?_,?_⟩
  · intro i
    dsimp only
    split
    · exact h
    exact integral_zero q
  simp [ite_mul,u]

theorem base_zero (q : C22ProjectiveRoot) (T : Keys) (Q : Signal) :
    Combination q T Q 0 := by
  exact ⟨fun _ => 0,fun _ => integral_zero q,by simp⟩

theorem Combination.add (h : Combination q T Q x) (k : Combination q T Q y) :
    Combination q T Q (x+y) := by
  obtain ⟨a,ha,he⟩ := h
  obtain ⟨b,hb,hf⟩ := k
  refine ⟨fun t => a t + b t,fun t => ?_,?_⟩
  · simpa using (ha t).add (hb t)
  rw [he,hf,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (add_mul _ _ _).symm

theorem Combination.rotate (h : Combination q T Q x) (t : F) :
    Combination q T Q (x * capWave q t) := by
  obtain ⟨a,ha,he⟩ := h
  refine ⟨fun i => a i * capWave q t,fun i => (ha i).massLead (integral_wave q t),?_⟩
  rw [he,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lin_sum (q : C22ProjectiveRoot) (T : Keys) (Q : Signal) (D : Keys) (f : F → ℂ)
    (h : ∀ t ∈ D, Combination q T Q (f t)) : Combination q T Q (∑ t ∈ D, f t) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact base_zero q T Q
  | @insert t D ht ih =>
    rw [Finset.sum_insert ht]
    exact (h t (Finset.mem_insert_self _ _)).add
      (ih fun x hx => h x (Finset.mem_insert.mpr (Or.inr hx)))

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
