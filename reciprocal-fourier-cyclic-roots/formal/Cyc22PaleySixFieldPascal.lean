module

public import Cyc22PaleyPascalPhysical

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

open Legendre.Kary.Signed.C22PrimeNewton (BelowDegree bounded_roots)

/-- Signed polynomial relation with degree bounds and nonzero second polynomial. -/
abbrev Fault (a b : ℕ) (P N : Keys) : Prop :=
  ∃ A B : Polynomial F, BelowDegree A a ∧ BelowDegree B b ∧ B ≠ 0 ∧
    (∀ i ∈ P, A.eval i + B.eval i = 0) ∧ (∀ i ∈ N, A.eval i - B.eval i = 0)

/-- Low-degree polynomial taking opposite nonzero constant values on the two sets. -/
abbrev Face (a : ℕ) (P N : Keys) : Prop :=
  ∃ A : Polynomial F, A.natDegree < a ∧
    ∃ t : F, t ≠ 0 ∧ (∀ i ∈ P, A.eval i = t) ∧ (∀ i ∈ N, A.eval i = -t)

theorem reverse_guard {a b : ℕ} {P N : Keys} (g : PascalGuard a b P N) :
    PascalGuard b a P N := by
  intro A B ha hb hp hn
  exact (g B A hb ha (fun i hi => (add_comm _ _).trans (hp i hi))
    (fun i hi => sub_eq_zero.mpr (sub_eq_zero.mp (hn i hi)).symm)).symm

theorem fault_or_guard {a b : ℕ} {P N : Keys} (hr : a ≤ (P ∪ N).card)
    (h : ¬Fault a b P N) : PascalGuard a b P N := by
  intro A B ha hb hp hn
  have hz : B = 0 := by
    by_contra he
    exact h ⟨A,B,ha,hb,he,hp,hn⟩
  refine ⟨bounded_roots ha hr ?_,hz⟩
  intro i hi
  rcases Finset.mem_union.mp hi with hi|hi
  · simpa [hz] using hp i hi
  · simpa [hz] using hn i hi

theorem actual_fault {q : C22ProjectiveRoot} {U V : Shore} {a b : ℕ}
    (hs : a+b = U.card) (hm : a = majority U) (hb : b ≤ a)
    (hr : a ≤ (keys V 0 ∪ keys V 1).card)
    (hn : (c22OrderedFourierMinor q U V).rank < U.card) :
    Fault a b (keys V 0) (keys V 1) := by
  by_contra h
  have hg := fault_or_guard hr h
  apply (ne_of_lt hn)
  apply guard_physical
  intro i j h₁ h₂
  rcases (show (i=a ∧ j=b) ∨ (i=b ∧ j=a) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hg
  · exact reverse_guard hg

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
