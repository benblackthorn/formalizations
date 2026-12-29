module

public import Cyc22PaleyEightNoSpareRepresent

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

/-- Sum of the weighted wave columns over the selected sites. -/
abbrev accumulated (q : C22ProjectiveRoot)
    (y : CentralFold.TripleJets.Labels) (T : Keys) (Q : Signal) : Vec ℂ :=
  fun i => ∑ t : T, Q t * col q y t i

theorem linear_minor (q : C22ProjectiveRoot)
    (y : CentralFold.TripleJets.Labels) (T : Keys) (Q : Signal) (b c : F) :
    br (accumulated q y T Q) (col q y b) (col q y c) =
      ∑ t : T, minor q y t b c * Q t := by
  simp only [br,accumulated,Finset.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [minor_read,br]
  ring

/-- Column relation combining the accumulated sum with three more weighted columns. -/
abbrev DependEight (q : C22ProjectiveRoot) (y : CentralFold.TripleJets.Labels) (T : Keys)
    (Q : Signal) (a b c : F) :=
  ∀ i, accumulated q y T Q i +
    (Q a*col q y a i + (Q b*col q y b i + Q c*col q y c i)) = 0

variable {q : C22ProjectiveRoot} {T : Keys} {Q : Signal}
    {y : CentralFold.TripleJets.Labels} {a b c : F}

theorem DependEight.cycle (h : DependEight q y T Q a b c) : DependEight q y T Q b c a := by
  intro i
  linear_combination h i

theorem DependEight.first_key (h : DependEight q y T Q a b c) :
    Combination q T Q (minor q y a b c * Q a) := by
  have P := cramer (A := col q y a) (B := col q y b) (C := col q y c)
    (Z := accumulated q y T Q) (s := Q a) (t := Q b) (u := Q c) (v := 1)
    (by simpa only [one_mul] using h)
  rw [one_mul,linear_minor,← minor_read] at P
  refine ⟨fun i => -minor q y i b c,?_,?_⟩
  · intro i
    simpa using (integral_minor q y i b c).neg
  rw [P,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (neg_mul _ _).symm

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
